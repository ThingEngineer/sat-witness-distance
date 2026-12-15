import Search

/- Candidate bit machine for draft 3. Its simulation in standard complexity
   models is an open proof obligation. No external library or oracle. -/
namespace SatReview

inductive Op where
  | push (side value : Bool) (next : Nat)
  | pop (side : Bool) (empty zero one : Nat)
  | toss (zero one : Nat)
  | stop (accept : Bool)

structure Clock where
  factor : Nat
  power : Nat

def Clock.bound (c : Clock) (size : Nat) := c.factor * (size+1)^c.power

structure Program where
  code : List Op
  clock : Clock

structure State where
  pc : Nat
  left : Bits
  right : Bits

def popNext (s : Bits) (empty zero one : Nat) :=
  match s with
  | [] => empty
  | false :: _ => zero
  | true :: _ => one

def nextState (s : State) (coin : Bool) : Op → State
  | .push false b j => ⟨j,b :: s.left,s.right⟩
  | .push true b j => ⟨j,s.left,b :: s.right⟩
  | .pop false e z o => ⟨popNext s.left e z o,s.left.drop 1,s.right⟩
  | .pop true e z o => ⟨popNext s.right e z o,s.left,s.right.drop 1⟩
  | .toss z o => ⟨if coin then o else z,s.left,s.right⟩
  | .stop _ => s

-- One tape slot per step. A missing slot reads false for deterministic runs.
def execute (code : List Op) : Nat → State → Bits → Bool × Bits
  | 0, _, _ => (false, [])
  | fuel+1, s, tape =>
    match code.get? s.pc with
    | none => (false, [])
    | some (.stop ok) => (ok, s.left)
    | some op => execute code fuel (nextState s ((tape.get? 0).getD false) op) (tape.drop 1)

def fuel (m : Program) (x : Bits) := m.clock.bound x.length
def run (m : Program) (x tape : Bits) := execute m.code (fuel m x) ⟨0,x,[]⟩ tape
def accepts (m : Program) (x tape : Bits) := (run m x tape).fst = true

-- Read exactly n bits, padding with false and ignoring overflow.
def output (m : Program) (x tape : Bits) (n : Nat) : Word n :=
  fun i => ((run m x tape).snd.get? i.val).getD false

abbrev Language := Bits → Prop
def InP (L : Language) := ∃ m, ∀ x, L x ↔ accepts m x []
def InNP (L : Language) := ∃ (m : Program) (c : Clock), ∀ x, L x ↔
  ∃ w : Bits, w.length ≤ c.bound x.length ∧ accepts m (unary x.length (x ++ w)) []
def InRP (L : Language) := ∃ m : Program, ∀ x,
  (L x → AtLeast 1 2 (fuel m x) (accepts m x)) ∧
  (∀ b : Bits, b.length = fuel m x → accepts m x b → L x)

def PEqNP := ∀ L, InP L ↔ InNP L
def RPEqNP := ∀ L, InRP L ↔ InNP L

abbrev Domain := (n : Nat) → CNF n → Prop
def ordinary3 : Domain := fun _ g => Width g
def restricted3 : Domain := fun _ g => ClassC g
def uniqueOn (D : Domain) : Domain := fun n g => D n g ∧ Unique g

def Deterministic (D : Domain) (r : Radius) :=
  ∃ m : Program, ∀ n g, D n g → Has g →
    Close r g (output m (putCNF g []) [] n)

def Randomized (D : Domain) (p : Chance) :=
  ∃ m : Program, ∀ n g, D n g → Has g →
    AtLeast p.num p.den (fuel m (putCNF g []))
      (fun b => Close Half g (output m (putCNF g []) b n))

-- These propositions specify the rational targets. They are NOT established.
def DeterministicTarget (D : Domain) :=
  (Deterministic D Half ↔ PEqNP) ∧
  (∀ e, Deterministic D (Beyond e) ↔ PEqNP)
def RandomizedTarget (D : Domain) :=
  ∀ p, (Randomized D p ↔ RPEqNP) ∧ (Randomized (uniqueOn D) p ↔ RPEqNP)
def DraftTargets :=
  DeterministicTarget ordinary3 ∧ DeterministicTarget restricted3 ∧
  RandomizedTarget ordinary3 ∧ RandomizedTarget restricted3

theorem halfImpliesBeyond (D : Domain) (e : Exponent) :
    Deterministic D Half → Deterministic D (Beyond e) := by
  intro h
  cases h with
  | intro m hm =>
    exact ⟨m,fun n g d s => weakenHalf e g _ (hm n g d s)⟩

theorem detRestrict (D F : Domain) (sub : ∀ n g, F n g → D n g) (r : Radius) :
    Deterministic D r → Deterministic F r := by
  intro h
  cases h with
  | intro m hm => exact ⟨m,fun n g d => hm n g (sub n g d)⟩

theorem randRestrict (D F : Domain) (sub : ∀ n g, F n g → D n g) (p : Chance) :
    Randomized D p → Randomized F p := by
  intro h
  cases h with
  | intro m hm => exact ⟨m,fun n g d => hm n g (sub n g d)⟩

-- Precisely four mathematical obligations remain at this interface.
structure CoreReductions : Prop where
  detHard : ∀ e, Deterministic restricted3 (Beyond e) → PEqNP
  detEasy : PEqNP → Deterministic ordinary3 Half
  randHard : ∀ p, Randomized (uniqueOn restricted3) p → RPEqNP
  randEasy : ∀ p, RPEqNP → Randomized ordinary3 p

theorem detSandwich (h : CoreReductions) (D : Domain)
    (small : ∀ n g, restricted3 n g → D n g)
    (large : ∀ n g, D n g → ordinary3 n g) : DeterministicTarget D := by
  have easy := fun hp => detRestrict ordinary3 D large Half (h.detEasy hp)
  have hard := fun e hd => h.detHard e (detRestrict D restricted3 small (Beyond e) hd)
  let q : Exponent := ⟨1,4,Nat.zero_lt_succ 0,Nat.le_add_right 3 1⟩
  exact ⟨⟨fun hd => hard q (halfImpliesBeyond D q hd), easy⟩,
         fun e => ⟨hard e, fun hp => halfImpliesBeyond D e (easy hp)⟩⟩

theorem randSandwich (h : CoreReductions) (D : Domain)
    (small : ∀ n g, restricted3 n g → D n g)
    (large : ∀ n g, D n g → ordinary3 n g) : RandomizedTarget D := by
  intro p
  have easy := fun hp => randRestrict ordinary3 D large p (h.randEasy p hp)
  have hard := fun hr => h.randHard p (randRestrict (uniqueOn D) (uniqueOn restricted3)
    (fun n g c => ⟨small n g c.left,c.right⟩) p hr)
  have weaken := randRestrict D (uniqueOn D) (fun _ _ d => d.left) p
  exact ⟨⟨fun hr => hard (weaken hr), easy⟩, ⟨hard,fun hp => weaken (easy hp)⟩⟩

theorem coreEquivalence : DraftTargets ↔ CoreReductions := by
  constructor
  · intro h
    exact ⟨fun e => (h.right.left.right e).mp, h.left.left.mpr,
      fun p => (h.right.right.right p).right.mp, fun p => (h.right.right.left p).left.mpr⟩
  · intro h
    have sub : ∀ n g, restricted3 n g → ordinary3 n g := fun _ g => classWidth g
    exact ⟨detSandwich h ordinary3 sub (fun _ _ d => d),
      detSandwich h restricted3 (fun _ _ d => d) sub,
      randSandwich h ordinary3 sub (fun _ _ d => d),
      randSandwich h restricted3 (fun _ _ d => d) sub⟩

#print axioms halfImpliesBeyond
#print axioms detRestrict
#print axioms randRestrict
#print axioms detSandwich
#print axioms randSandwich
#print axioms coreEquivalence
end SatReview

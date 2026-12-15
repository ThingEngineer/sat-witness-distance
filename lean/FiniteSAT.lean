import Pilot

/- Draft 3, §§1–2. Zero-based variable indices. Init only.
   Width is a promise on inputs. Even outside it the verifier is total. -/
namespace SatReview

abbrev Word (n : Nat) := Fin n → Bool
structure Lit (n : Nat) where
  idx : Fin n
  sign : Bool
abbrev Clause (n : Nat) := List (Lit n)
abbrev CNF (n : Nat) := List (Clause n)
variable {n : Nat}

def Width (g : CNF n) : Prop := ∀ c, c ∈ g → c.length ≤ 3

def clauseEval (a : Nat → Bool) : Clause n → Bool
  | [] => false
  | l :: ls => (a l.idx.val == l.sign) || clauseEval a ls

def eval (a : Nat → Bool) : CNF n → Bool
  | [] => true
  | c :: cs => clauseEval a c && eval a cs

def Accept (g : CNF n) (a : Nat → Bool) := eval a g = true
def Sat (g : CNF n) (w : Word n) := Accept g (extend n w)
def Has (g : CNF n) := ∃ w, Sat g w
def Unique (g : CNF n) :=
  ∃ w, Sat g w ∧ ∀ v, Sat g v → ∀ i, w i = v i

theorem clauseLocal (c : Clause n) (a b : Nat → Bool)
    (h : ∀ i, i < n → a i = b i) : clauseEval a c = clauseEval b c := by
  induction c with
  | nil => rfl
  | cons l ls ih => rw [clauseEval, clauseEval, h l.idx.val l.idx.isLt, ih]

theorem formulaLocal (g : CNF n) (a b : Nat → Bool)
    (h : ∀ i, i < n → a i = b i) : eval a g = eval b g := by
  induction g with
  | nil => rfl
  | cons c cs ih => rw [eval, eval, clauseLocal c a b h, ih]

theorem onlyDeclared (g : CNF n) : ReadsOnly n (Accept g) := by
  intro a b h ha
  exact (formulaLocal g a b h).symm.trans ha

theorem finiteUnique (g : CNF n) :
    (∃ a, Accept g a ∧ ∀ b, Accept g b → ∀ i, i < n → a i = b i) ↔ Unique g :=
  uniquePrefix n (Accept g) (onlyDeclared g)

theorem finiteSat (g : CNF n) (a : Nat → Bool) :
    Sat g (restrict n a) ↔ Accept g a := by
  have h : ∀ i, i < n → a i = extend n (restrict n a) i := by
    intro i hi
    unfold extend
    rw [dif_pos hi]
    rfl
  exact ⟨onlyDeclared g _ _ (fun i hi => (h i hi).symm), onlyDeclared g a _ h⟩

-- Prefix Hamming distance. Count exactly positions 0,...,k−1.
def dist (a b : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k+1 => dist a b k + bit (xor2 (a k) (b k))

def ham (z w : Word n) := dist (extend n z) (extend n w) n

theorem distanceLocal (a b c : Nat → Bool) (k : Nat)
    (h : ∀ i, i < k → b i = c i) : dist a b k = dist a c k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [dist, dist, h k (Nat.lt_succ_self k),
        ih (fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self k)))]

def Half (n d : Nat) : Prop := d+d ≤ n
structure Exponent where
  a : Nat
  b : Nat
  pos : 0 < a
  small : a+a < b

def Beyond (e : Exponent) (n d : Nat) : Prop :=
  Half n d ∨ Nat.pow (d+d-n) e.b ≤ Nat.pow 2 e.b * Nat.pow n e.a

abbrev Radius := Nat → Nat → Prop
def Close (r : Radius) (g : CNF n) (z : Word n) :=
  ∃ w, Sat g w ∧ r n (ham z w)

theorem finiteClose (r : Radius) (g : CNF n) (z : Word n) :
    (∃ a, Accept g a ∧ r n (dist (extend n z) a n)) ↔ Close r g z := by
  constructor
  · intro h
    cases h with
    | intro a ha =>
      refine ⟨restrict n a, (finiteSat g a).mpr ha.left, ?_⟩
      have loc : ∀ i, i < n → a i = extend n (restrict n a) i := by
        intro i hi
        unfold extend
        rw [dif_pos hi]
        rfl
      unfold ham
      rw [← distanceLocal (extend n z) a _ n loc]
      exact ha.right
  · intro h
    cases h with
    | intro w hw => exact ⟨extend n w, hw⟩

theorem weakenHalf (e : Exponent) (g : CNF n) (z : Word n) :
    Close Half g z → Close (Beyond e) g z := by
  intro h
  cases h with
  | intro w hw => exact ⟨w, hw.left, Or.inl hw.right⟩

-- A useful guard against accidentally permitting a list of two outputs.
theorem oppositeSum (a b : Nat → Bool) (k : Nat) :
    dist a b k + dist (fun i => !(a i)) b k = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [dist, dist]
    have swap (x y u v : Nat) : x+y+(u+v) = x+u+(y+v) := by
      rw [Nat.add_assoc, ← Nat.add_assoc y, Nat.add_comm y u, Nat.add_assoc u,
          ← Nat.add_assoc]
    rw [swap, ih]
    cases a k <;> cases b k <;> rfl

#print axioms clauseLocal
#print axioms formulaLocal
#print axioms onlyDeclared
#print axioms finiteUnique
#print axioms finiteSat
#print axioms distanceLocal
#print axioms finiteClose
#print axioms weakenHalf
#print axioms oppositeSum
end SatReview

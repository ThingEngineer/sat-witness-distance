import Logic
namespace SatReview.Gen

def active (a : Env) (x : Aux) := av a x == av a root
def mass (a : Env) : Signals → Nat
  | [] => 0
  | x :: xs => bit (active a x) + mass a xs
def early (xs : Signals) (i : Nat) := ∀ x, x ∈ xs → x.id < i

theorem earlier {i j : Nat} (xs : Signals) (h : early xs i) (le : i ≤ j) :
    early xs j := fun x hx => Nat.lt_of_lt_of_le (h x hx) le

theorem sameAux (a b : Env) (i : Nat) (x : Aux) (e : preserve a b i) (h : x.id < i) :
    av b x = av a x := oldWire a b i e (liftA x) h

theorem sameMass (a b : Env) (i : Nat) (xs : Signals) (pos : 0 < i)
    (h : early xs i) (e : preserve a b i) : mass b xs = mass a xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [mass,mass,ih (fun y hy => h y (List.Mem.tail _ hy))]
    unfold active
    rw [sameAux a b i x e (h x (List.Mem.head _)),sameAux a b i root e pos]

theorem keepTo {a b : Env} {i j : Nat} (e : preserve a b j) (h : i ≤ j) : preserve a b i :=
  fun k hk => e k (Nat.lt_of_lt_of_le hk h)
theorem keepBoth {a b c : Env} {i : Nat} (e : preserve a b i) (f : preserve b c i) :
    preserve a c i := fun j hj => (f j hj).trans (e j hj)
theorem keepNext {a b : Env} {i : Nat} (h : preserve a b i) (e : b i = a i) :
    preserve a b (i+1) := by
  intro j hj
  cases Nat.lt_or_ge j i with
  | inl p => exact h j p
  | inr p => rw [Nat.le_antisymm (Nat.le_of_lt_succ hj) p]; exact e

-- All internal labels are in [i,j). Every digit column has at most
-- one active leaf. Selection additionally forbids two active children.
structure Layer (sel : Bool) (i : Nat) (xs : Signals) (j : Nat) (ys : Signals)
    (rs : Rows) : Prop where
  grows : i ≤ j
  ends : early ys j
  stable : ∀ a b, valid a rs → preserve a b j → valid b rs
  unique : ∀ a b, valid a rs → valid b rs → preserve a b i → preserve a b j
  balance : ∀ a, valid a rs → (sel = true ∨ mass a xs ≤ 1) → mass a ys = mass a xs
  extend : ∀ a, mass a xs ≤ 1 → ∃ b, preserve a b i ∧ valid b rs

def excludes (x y r : Bool) := ((!x || !y || !r) = true ∧ (x || y || r) = true)
theorem exclusionBits (x y r : Bool) :
    excludes x y r ↔ bit (x == r) + bit (y == r) ≤ 1 := by
  unfold excludes
  cases x <;> cases y <;> cases r <;> decide

theorem relativeOr (x y r : Bool) (h : bit (x == r) + bit (y == r) ≤ 1) :
    bit (maj x y r == r) = bit (x == r) + bit (y == r) := by
  revert h
  cases x <;> cases y <;> cases r <;> decide

theorem twoMass (a : Env) (x y : Aux) :
    mass a [x,y] = bit (active a x) + bit (active a y) := rfl

theorem exclusionLaw (a : Env) (x y : Aux) (i : Nat) :
    valid a ((seqB (emitA (inv x) (inv y) (inv root)) fun _ =>
      seqB (emitA x y root) fun _ => done (aux i)) (i+1)).rows ↔ mass a [x,y] ≤ 1 := by
  have h : valid a [⟨liftA (inv x),liftA (inv y),liftA (inv root)⟩,
      ⟨liftA x,liftA y,liftA root⟩] ↔ excludes (av a x) (av a y) (av a root) := by
    rw [valid,valid,valid]
    unfold excludes
    rw [← invVal,← invVal,← invVal]
    exact ⟨fun p => ⟨p.left,p.right.left⟩,fun p => ⟨p.left,p.right,True.intro⟩⟩
  exact h.trans (exclusionBits _ _ _)

theorem auxRead (a : Env) (i : Nat) : av a (aux i) = a i := by
  unfold av readW liftA aux
  cases a i <;> rfl

theorem coupleLaw (a : Env) (x y : Aux) (sel : Bool) (i : Nat) :
    valid a (couple sel x y i).rows ↔
    a i = maj (av a x) (av a y) (av a root) ∧ (sel = true → mass a [x,y] ≤ 1) := by
  have m := majorityTruth a x y root false i
  rw [auxRead] at m
  cases sel with
  | false =>
    have s := joinValid a (majority x y root false i).rows []
    exact ⟨fun p => ⟨m.mp (s.mp p).left,fun e => by cases e⟩,
      fun p => s.mpr ⟨m.mpr p.left,True.intro⟩⟩
  | true =>
    have t := exclusionLaw a x y i
    have s := joinValid a (majority x y root false i).rows
      ((seqB (emitA (inv x) (inv y) (inv root)) fun _ =>
        seqB (emitA x y root) fun _ => done (aux i)) (i+1)).rows
    exact ⟨fun p => ⟨m.mp (s.mp p).left,fun _ => t.mp (s.mp p).right⟩,
      fun p => s.mpr ⟨m.mpr p.left,t.mpr (p.right rfl)⟩⟩

#print axioms earlier
#print axioms sameAux
#print axioms sameMass
#print axioms keepTo
#print axioms keepBoth
#print axioms keepNext
#print axioms exclusionBits
#print axioms relativeOr
#print axioms twoMass
#print axioms exclusionLaw
#print axioms auxRead
#print axioms coupleLaw
end SatReview.Gen


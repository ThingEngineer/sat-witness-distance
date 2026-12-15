import CutsOrder
namespace SatReview.Gen.Hist.VM.Cuts
open Names Iso Aff
-- Positive reals as rounded lower cuts of the nonnegative rationals.
structure Positive where
  lower : Ratio → Prop
  positive : lower zero
  bounded : ∃ q, ¬lower q
  down : ∀ {x y}, le x y → lower y → lower x
  rounded : ∀ {x}, lower x → ∃ y, lt x y ∧ lower y

def rational (r : Ratio) (h : 0 < r.num) : Positive where
  lower := fun q => lt q r
  positive := by unfold lt zero; dsimp only; rw [Nat.zero_mul,Nat.mul_one]; exact h
  bounded := ⟨r,Nat.lt_irrefl _⟩
  down := fun a b => thenLt a b
  rounded := fun a => ⟨_,middle a⟩

def below (x : Positive) (q : Ratio) := ∃ r, ¬x.lower r ∧ lt r q

theorem rationalBelow (x y : Ratio) (a : 0 < x.num) :
    below (rational x a) y ↔ lt x y := by
  constructor
  · intro h
    cases h with
    | intro r v =>
      have l : le x r := by
        cases Nat.lt_or_ge (r.num*x.den) (x.num*r.den) with
        | inl w => exact False.elim (v.left w)
        | inr w => exact w
      exact thenLt l v.right
  · intro h
    exact ⟨x,Nat.lt_irrefl _,h⟩

theorem separate {x : Positive} {q r : Ratio} (a : x.lower q) (b : ¬x.lower r) : lt q r := by
  cases Nat.lt_or_ge (q.num*r.den) (r.num*q.den) with
  | inl e => exact e
  | inr e => exact False.elim (b (x.down e a))

theorem openRight (q : Ratio) : lt half q ↔ q.den < q.num+q.num := by
  unfold lt half
  dsimp only
  rw [Nat.one_mul,Nat.mul_comm,twiceN]
  exact Iff.rfl

theorem openLeft (q : Ratio) : lt q half ↔ q.num+q.num < q.den := by
  unfold lt half
  dsimp only
  rw [Nat.one_mul,Nat.mul_comm,twiceN]
  exact Iff.rfl

theorem underOne (q : Ratio) : lt q one ↔ q.num < q.den := by
  unfold lt one
  dsimp only
  rw [Nat.one_mul,Nat.mul_one]
  exact Iff.rfl
#print axioms rationalBelow
#print axioms separate
#print axioms openRight
#print axioms openLeft
#print axioms underOne
end SatReview.Gen.Hist.VM.Cuts

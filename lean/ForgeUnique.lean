import ForgeReduce
namespace SatReview.Gen.Hist.VM.Forge
open Names Iso Aff Selector Schedule Query
theorem radixLt (a b : Bool) {i j : Nat} (l : i < j) :
    bit a + 2*i < bit b + 2*j := by
  have h := Nat.mul_le_mul_left 2 l
  rw [Nat.mul_succ] at h
  have k : bit a < 2 := by cases a <;> decide
  rw [Nat.add_comm (bit a)]
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left k _) (Nat.le_trans h (Nat.le_add_left _ _))

theorem radixUnique (a b : Bool) (i j : Nat) (e : bit a+2*i = bit b+2*j) :
    a = b ∧ i = j := by
  have u : i ≤ j := by
    cases Nat.lt_or_ge j i with
    | inl z => exact False.elim (Nat.not_le_of_gt (radixLt b a z) (Nat.le_of_eq e))
    | inr z => exact z
  have v : j ≤ i := by
    cases Nat.lt_or_ge i j with
    | inl z => exact False.elim (Nat.not_le_of_gt (radixLt a b z) (Nat.le_of_eq e.symm))
    | inr z => exact z
  have l := Nat.le_antisymm u v
  cases l
  rw [Nat.add_comm (bit a),Nat.add_comm (bit b)] at e
  have f := Rank.cancelEq e
  cases a <;> cases b <;> first | exact ⟨rfl,rfl⟩ | cases f

theorem tidyUnique {a b : Bits} (h : tidy a) (k : tidy b)
    (e : Selector.val a = Selector.val b) : a = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons x b =>
      have z := valLower k (i:=0) (Nat.succ_pos _)
      rw [← e] at z
      cases z
  | cons x a ih =>
    cases b with
    | nil =>
      have z := valLower h (i:=0) (Nat.succ_pos _)
      rw [e] at z
      cases z
    | cons y b =>
      have u := radixUnique x y (Selector.val a) (Selector.val b) e
      rw [u.left,ih h.left k.left u.right]
#print axioms radixLt
#print axioms radixUnique
#print axioms tidyUnique
end SatReview.Gen.Hist.VM.Forge

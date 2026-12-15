import SelectDigits
namespace SatReview.Gen.Hist.VM.Selector
open Names Iso Aff
theorem valUpper (a : Bits) : val a < 2^a.length := by
  induction a with
  | nil => exact Nat.succ_pos _
  | cons x a ih =>
    rw [valCons,List.length_cons,Nat.pow_succ,Nat.mul_comm _ 2]
    have u := Nat.mul_le_mul_left 2 ih
    rw [Nat.mul_succ] at u
    have e : bit x ≤ 1 := by cases x <;> decide
    rw [Nat.add_comm (bit x)]
    exact Nat.le_trans (Nat.succ_le_succ (Nat.add_le_add_left e _)) u

theorem valLower {a : Bits} (t : tidy a) {i : Nat} (h : i < a.length) :
    2^i ≤ val a := by
  induction a generalizing i with
  | nil => cases h
  | cons x a ih =>
    cases i with
    | zero =>
      cases a with
      | nil =>
        have e := t.right rfl
        rw [e]
        exact Nat.le_refl _
      | cons y b =>
        have g := ih t.left (show 0 < (y::b).length from Nat.succ_pos _)
        rw [valCons]
        exact Nat.le_trans (Nat.le_trans g (by
          have z := Nat.mul_le_mul_right (val (y::b)) (show 1 ≤ 2 by decide)
          rw [Nat.one_mul] at z
          exact z)) (Nat.le_add_left _ _)
    | succ i =>
      rw [valCons,Nat.pow_succ,Nat.mul_comm]
      exact Nat.le_trans (Nat.mul_le_mul_left 2 (ih t.left (Nat.le_of_succ_le_succ h)))
        (Nat.le_add_left _ _)

theorem widthExact {a : Bits} {d : Nat} (t : tidy a) (l : val a+1 = Walsh.targetRows d) :
    a.length = Walsh.addressWidth d := by
  have h := Walsh.leastWidth d
  rw [← l] at h
  apply Nat.le_antisymm
  · cases Nat.lt_or_ge (Walsh.addressWidth d) a.length with
    | inl e => exact False.elim (Nat.not_le_of_gt h.left (valLower t e))
    | inr e => exact e
  · cases Nat.lt_or_ge a.length (Walsh.addressWidth d) with
    | inl e => exact False.elim (Nat.not_le_of_gt (valUpper a) (Nat.le_of_lt_succ (h.right _ e)))
    | inr e => exact e
#print axioms valUpper
#print axioms valLower
#print axioms widthExact
end SatReview.Gen.Hist.VM.Selector

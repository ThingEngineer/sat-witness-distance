import ActiveReached
namespace SatReview.Gen.Hist.VM.Guarded
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def test (w n : Nat) := decide (w+1 < (Forge.binary n).length)
theorem criterion (w n : Nat) : test w n = true ↔ 2^w+2^w ≤ n := by
  have a : 2^w+2^w = 2^(w+1) := by rw [Nat.pow_succ,Nat.mul_succ,Nat.mul_one]
  rw [a,test]
  constructor
  · intro h
    have u := valLower (a:=Forge.binary n) (cleanDigits (Nat.le_refl n)) (of_decide_eq_true h)
    rw [binValue] at u
    exact u
  · intro h
    apply decide_eq_true
    cases Nat.lt_or_ge (w+1) (Forge.binary n).length with
    | inl g => exact g
    | inr g =>
      have z := valUpper (Forge.binary n)
      rw [binValue] at z
      exact False.elim (Nat.not_le_of_gt z (Nat.le_trans (powMono g) h))
theorem live (x : Bits) (w : Nat) :
    Revise.live (x.drop w) = decide (w < x.length) := by
  induction w generalizing x with
  | zero =>
    cases x with
    | nil => rfl
    | cons v vs => exact (decide_eq_true (Nat.succ_pos vs.length)).symm
  | succ w ih =>
    cases x with
    | nil => exact (decide_eq_false (Nat.not_lt_zero _)).symm
    | cons v vs =>
      cases Nat.lt_or_ge w vs.length with
      | inl h =>
        have a := ih vs
        rw [decide_eq_true h] at a
        exact a.trans (decide_eq_true (Nat.succ_lt_succ h)).symm
      | inr h =>
        have a := ih vs
        rw [decide_eq_false (fun e => Nat.not_le_of_gt e h)] at a
        exact a.trans (decide_eq_false (fun e => Nat.not_le_of_gt e (Nat.succ_le_succ h))).symm
#print axioms criterion
#print axioms live
end SatReview.Gen.Hist.VM.Guarded

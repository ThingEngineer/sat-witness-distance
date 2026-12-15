import QueryHistory
namespace SatReview.Gen.Hist.VM.Query
open Names Iso Aff Selector Schedule
theorem bitsBound {a k : Nat} (h : a < 2^k) (t : Nat) : (digits t a).length ≤ k := by
  induction k generalizing a t with
  | zero =>
    have z := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)
    rw [z]
    cases t <;> exact Nat.le_refl _
  | succ k ih =>
    cases t with
    | zero => exact Nat.zero_le _
    | succ t =>
      cases a with
      | zero => exact Nat.zero_le _
      | succ a =>
        have u := qrDecomp (a+1) 2
        have r : 2*((a+1)/2) ≤ a+1 :=
          Nat.le_trans (Nat.le_add_left _ ((a+1)%2)) (Nat.le_of_eq u)
        rw [Nat.pow_succ,Nat.mul_comm] at h
        have l : (a+1)/2 < 2^k := by
          cases Nat.lt_or_ge ((a+1)/2) (2^k) with
          | inl e => exact e
          | inr e => exact False.elim (Nat.not_le_of_gt h (Nat.le_trans (Nat.mul_le_mul_left 2 e) r))
        exact Nat.succ_le_succ (ih l t)

def numCap (D : Nat) := 2*(D+1)+1
theorem putBound {a D : Nat} (l : a ≤ 2^D) (z : Bits) :
    (putNumber a z).length ≤ numCap D + z.length := by
  have e : 2^D < 2^(D+1) := by
    rw [Nat.pow_succ,Nat.mul_succ,Nat.mul_one]
    exact Nat.add_le_add_left (show 1 ≤ 2^D from powPos _) (2^D)
  rw [numberLen]
  exact Nat.add_le_add_right (Nat.succ_le_succ (Nat.mul_le_mul_left 2
    (bitsBound (Nat.lt_of_le_of_lt l e) _))) _
#print axioms bitsBound
#print axioms putBound
end SatReview.Gen.Hist.VM.Query

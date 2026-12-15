import SelectAffine
namespace SatReview.Gen.Hist.VM.Selector
open Names Iso Aff
theorem minDen (q : Chance) : 3 ≤ q.den := by
  have e := q.belowOne
  have l := q.advantage
  cases z : q.den with
  | zero => rw [z] at e; cases e
  | succ d =>
    rw [z] at e l
    have u := Nat.le_of_lt_succ e
    have t := Nat.lt_of_lt_of_le l (Nat.add_le_add u u)
    cases d with
    | zero => exact False.elim (Nat.not_le_of_gt t (by decide))
    | succ d =>
      cases d with
      | zero => exact False.elim (Nat.not_le_of_gt t (by decide))
      | succ d => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _)))

theorem minSide (q : Chance) : 13824 ≤ Walsh.sideLength q :=
  Nat.mul_le_mul_right 8 (Nat.mul_le_mul_right (72*2) (Nat.mul_le_mul_left 4 (minDen q)))

theorem widthFloor {N M n m k : Nat} (v : n ≤ N) (w : m ≤ M)
    (h : 2^k < Walsh.targetRows (Walsh.dimension n m)) :
    k+1 ≤ Walsh.addressWidth (Walsh.dimension N M) := by
  have z := Nat.add_le_add (Nat.add_le_add_right v 2) w
  have i : Walsh.dimension n m ≤ Walsh.dimension N M := Nat.pow_le_pow_of_le_left z 8
  have l := Nat.mul_le_mul_left 2 (Walsh.triplesMono (Nat.succ_le_succ i))
  have t := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le h l) (Walsh.leastWidth (Walsh.dimension N M)).left
  cases Nat.lt_or_ge k (Walsh.addressWidth (Walsh.dimension N M)) with
  | inl s => exact s
  | inr s => exact False.elim (Nat.not_le_of_gt t (powMono s))

theorem arityFloor {N M k : Nat} {q : Chance}
    (u : Walsh.addressBits (Walsh.dimension N M) (Walsh.sideLength q) ≤ N)
    (l : k ≤ Walsh.addressWidth (Walsh.dimension N M)) :
    (k+k)*square 13824+1 ≤ N :=
  Nat.le_trans (Nat.succ_le_succ
    (Nat.mul_le_mul (Nat.add_le_add l l) (Nat.mul_le_mul (minSide q) (minSide q)))) u

theorem positiveN {N M : Nat} {q : Chance}
    (u : Walsh.addressBits (Walsh.dimension N M) (Walsh.sideLength q) ≤ N) : 1 ≤ N :=
  Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) u
#print axioms minDen
#print axioms minSide
#print axioms widthFloor
#print axioms arityFloor
#print axioms positiveN
end SatReview.Gen.Hist.VM.Selector

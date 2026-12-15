import TwinAxisRecord
namespace SatReview.Gen.Hist.VM.Height
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
theorem depth {t C k : Nat} (p : 0 < C) (h : t ≤ C^k) (m : Nat) :
    findDepth C t m ≤ k := by
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    cases Nat.lt_or_ge m k with
    | inl l =>
      rw [findDepth]
      cases Nat.lt_or_ge (C^m) t with
      | inl u => rw [if_neg (Nat.not_le_of_gt u)]; exact l
      | inr u => rw [if_pos u]; exact ih
    | inr l =>
      rw [findDepth,if_pos (Nat.le_trans h (Nat.pow_le_pow_of_le_right p l))]
      exact ih
theorem size (n m : Nat) :
    Walsh.scaleFor n m ≤ 2^Walsh.addressWidth (Walsh.dimension n m) := by
  let D := Walsh.dimension n m
  have p : 0 < D := Walsh.dimensionPositive n m
  have t : D ≤ Walsh.triples D := by
    have k := Nat.mul_le_mul_left D (Nat.mul_pos p p)
    rw [Nat.mul_one] at k
    exact k
  have l := Nat.pow_le_pow_of_le_right (Walsh.scalePositive n m) (show 1 ≤ 8 by decide)
  rw [Nat.pow_succ,Nat.pow_zero,Nat.one_mul] at l
  exact Nat.le_trans l (Nat.le_trans t (Nat.le_of_lt (Walsh.widthRoom D)))
theorem small {n m s : Nat} (g : CNF n) (f : CNF m)
    (p : 0 < s) (h : inputSize g ≤ inputSize f) :
    let w := Walsh.addressWidth (Walsh.dimension m f.length)
    heightFor s g ≤ w+w := by
  let w := Walsh.addressWidth (Walsh.dimension m f.length)
  have v : inputSize g ≤ 2^w := Nat.le_trans h (size m f.length)
  have t := Nat.mul_le_mul_right w p
  rw [Nat.one_mul] at t
  have k : inputSize g ≤ (2^s)^w := by
    rw [powerRepeat]
    exact Nat.le_trans v (Nat.pow_le_pow_of_le_right (by decide : 0 < 2) t)
  exact Nat.add_le_add (depth (powPos _) k _) (Walsh.widthPositive _)
#print axioms depth
#print axioms size
#print axioms small
end SatReview.Gen.Hist.VM.Height

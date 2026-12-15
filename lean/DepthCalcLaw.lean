import DepthCalcHalf
namespace SatReview.Gen.Hist.VM.DepthCalc
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def depth (s n : Nat) := findDepth (2^s) (n+1) (n+1)

theorem law (s n k : Nat) : depth (s+1) n ≤ k ↔ n < (2^(s+1))^k := by
  have p := powPos (s+1)
  constructor
  · intro h
    have u := Nat.mul_le_mul_right (n+1) (Nat.succ_pos s)
    rw [Nat.one_mul] at u
    have v : n+1 ≤ (2^(s+1))^(n+1) := by
      rw [powerRepeat]
      exact Nat.le_trans u (Nat.le_trans (Nat.le_succ _) (powerLower _))
    exact Nat.le_trans (depthBounds (Nat.succ_pos n) p _ v).left (Nat.pow_le_pow_of_le_right p h)
  exact fun h => Height.depth p h _

theorem shrink (s n : Nat) : reduce s n ≤ n :=
  Nat.le_of_succ_le_succ ((fits s n (n+1)).mpr (Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
    (by have a := Nat.mul_le_mul_right (n+1) (powPos s); rw [Nat.one_mul] at a; exact a)))

theorem strict (s n : Nat) : reduce (s+1) (n+1) ≤ n := by
  apply Nat.le_trans (shrink s (half (n+1)))
  cases Nat.lt_or_ge (half (n+1)) (n+1) with
  | inl a => exact Nat.le_of_succ_le_succ a
  | inr a =>
    have b := Nat.le_trans (Nat.mul_le_mul_left 2 a) (bounds (n+1)).left
    rw [twiceN] at b
    exact False.elim (Nat.not_le_of_gt (Nat.succ_le_succ (Nat.le_add_right (n+1) n)) b)

theorem base (s : Nat) : depth (s+1) 0 = 0 :=
  Nat.eq_zero_of_le_zero ((law s 0 0).mpr (by rw [Nat.pow_zero]; exact Nat.succ_pos _))

theorem step (s n : Nat) :
    depth (s+1) (n+1) = depth (s+1) (reduce (s+1) (n+1))+1 := by
  have h : ∀ k, depth (s+1) (n+1) ≤ k+1 ↔ depth (s+1) (reduce (s+1) (n+1)) ≤ k := by
    intro k
    apply Iff.trans (law _ _ _)
    rw [Nat.pow_succ,Nat.mul_comm]
    exact Iff.trans (fits _ _ _).symm (law _ _ _).symm
  apply Nat.le_antisymm ((h _).mpr (Nat.le_refl _))
  generalize e : depth (s+1) (n+1) = m
  cases m with
  | zero =>
    have l := (law s (n+1) 0).mp (Nat.le_of_eq e)
    rw [Nat.pow_zero] at l
    exact False.elim (Nat.not_le_of_gt l (Nat.succ_pos _))
  | succ k => exact Nat.succ_le_succ ((h k).mp (Nat.le_of_eq e))
#print axioms law
#print axioms shrink
#print axioms strict
#print axioms base
#print axioms step
end SatReview.Gen.Hist.VM.DepthCalc

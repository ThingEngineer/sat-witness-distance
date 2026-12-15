import Finish
namespace SatReview.Gen.Hist
open Names
variable {r B now old : Nat} {m : MapData}
-- At least 1/B of the residues deleted in every full block.
structure Pace (B r : Nat) (m : MapData) (now old : Nat) : Prop where
  step : Step r m now old
  ask : 2^r+2^r ≤ old
  rate : 2^r ≤ B*(2^r-m.kept.length)

theorem twoBlocks (p : Pace B r m now old) : 2 ≤ m.q := by
  cases p.step.right with
  | intro t ht =>
    cases Nat.lt_or_ge m.q 2 with
    | inr ge => exact ge
    | inl lt =>
      have a := Rank.blockLt lt ht.left
      rw [← ht.right.right,Nat.mul_succ,Nat.mul_one] at a
      exact False.elim (Nat.not_le_of_gt a p.ask)

theorem twoLeft (p : Pace B r m now old) : 2 ≤ now := by
  cases p.step.right with
  | intro t ht =>
    have a : 1*2 ≤ m.kept.length*m.q := Nat.mul_le_mul p.step.left.pos (twoBlocks p)
    rw [ht.right.left]
    exact Nat.le_trans a (Nat.le_add_right _ _)

theorem cancelSub {k j : Nat} (h : j ≤ k) : k-j+j = k := by
  cases Nat.le.dest h with
  | intro u hu => rw [← hu,Rank.subtractPrefix,Nat.add_comm]

theorem budgetDrop (p : Pace B r m now old) : old + (B+B)*now ≤ (B+B)*old := by
  cases p.step.right with
  | intro t ht =>
    have ask := p.ask
    rw [ht.right.right] at ask
    have bound := Rank.shrinkage p.step.left.size ht.left ask
    rw [← ht.right.right,← ht.right.left] at bound
    have a := Nat.le_trans (Nat.mul_le_mul_right old p.rate)
      (by rw [Rank.reassoc]; exact Nat.mul_le_mul_left B bound)
    have e : B*(2^r+2^r) = 2^r*(B+B) := by
      rw [Nat.mul_add,Nat.mul_add,Nat.mul_comm B]
    rw [← Rank.reassoc B (2^r+2^r),e,Rank.reassoc] at a
    have lt := Nat.le_of_mul_le_mul_left a (powPos r)
    have small : now ≤ old := by
      rw [ht.right.left,ht.right.right]
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ p.step.left.size) _
    have s := Nat.add_le_add_right lt ((B+B)*now)
    rw [← Nat.mul_add,cancelSub small] at s
    exact s

#print axioms twoBlocks
#print axioms twoLeft
#print axioms cancelSub
#print axioms budgetDrop
end SatReview.Gen.Hist

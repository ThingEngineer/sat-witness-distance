import AxisSize
namespace SatReview.Gen.Hist
open Names
def PolyAt (D c k x : Nat) := x ≤ c*D^k

variable {D c k x y z m n j : Nat}
theorem atConst (p : 0 < D) (c k : Nat) : PolyAt D c k c := by
  have l := Nat.mul_le_mul_left c (powerPositive p k)
  rw [Nat.mul_one] at l
  exact l

theorem atPower (D k : Nat) : PolyAt D 1 k (D^k) :=
  Nat.le_of_eq (Nat.one_mul _).symm

theorem atUnit (h : x ≤ D) : PolyAt D 1 1 x := by
  unfold PolyAt
  rw [Nat.one_mul,Nat.pow_succ,Nat.pow_zero,Nat.one_mul]
  exact h

theorem atLess (h : PolyAt D c k x) (l : y ≤ x) : PolyAt D c k y := Nat.le_trans l h

theorem atDegree (p : 0 < D) (h : PolyAt D c k x) (l : k ≤ j) : PolyAt D c j x :=
  Nat.le_trans h (Nat.mul_le_mul_left _ (Nat.pow_le_pow_of_le_right p l))

theorem atPlus (h : PolyAt D c k x) (g : PolyAt D m k y) : PolyAt D (c+m) k (x+y) :=
  Nat.le_trans (Nat.add_le_add h g) (Nat.le_of_eq (Rank.addProduct _ _ _).symm)

theorem atFactor (a : Nat) (h : PolyAt D c k x) : PolyAt D (a*c) k (a*x) :=
  Nat.le_trans (Nat.mul_le_mul_left _ h) (Nat.le_of_eq (Rank.reassoc _ _ _).symm)

theorem atTimes (h : PolyAt D c k x) (g : PolyAt D m n y) : PolyAt D (c*m) (k+n) (x*y) := by
  have l := Nat.mul_le_mul h g
  rw [mulPair,← powerSum] at l
  exact l

theorem atRevTimes (h : PolyAt D c k x) (g : PolyAt D m n y) : PolyAt D (c*m) (n+k) (x*y) := by
  rw [Nat.add_comm n k]
  exact atTimes h g

theorem atBound (h : PolyAt D c k x) (g : c ≤ D) : x ≤ D^(k+1) := by
  have v := Nat.mul_le_mul_right (D^k) g
  rw [Nat.mul_comm D,← Nat.pow_succ] at v
  exact Nat.le_trans h v

#print axioms atConst
#print axioms atPower
#print axioms atUnit
#print axioms atLess
#print axioms atDegree
#print axioms atPlus
#print axioms atFactor
#print axioms atTimes
#print axioms atRevTimes
#print axioms atBound
end SatReview.Gen.Hist

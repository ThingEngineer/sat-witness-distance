import NetSearch
namespace SatReview.Gen.Hist
open Names
theorem squareGap (r b : Nat) : square (r+b) = square (delta r b) + 4*(r*b) := by
  have f (x y : Nat) : square (x+(x+y)) = square y + 4*(x*(x+y)) := by
    rw [← Nat.add_assoc,← twiceN,sqPlus,sqScale,Nat.mul_add x,Rank.reassoc 2 x y,← Rank.reassoc 2,
      Nat.mul_add 4,Nat.add_comm (square 2*square x),Nat.add_assoc]
    rfl
  cases deltaSplit r b with
  | inl h =>
    exact (congrArg (fun n => square (r+n)) h.symm).trans
      ((f r (delta r b)).trans (congrArg (fun n => square (delta r b)+4*(r*n)) h))
  | inr h =>
    rw [Nat.add_comm r b,Nat.mul_comm r b]
    exact (congrArg (fun n => square (b+n)) h.symm).trans
      ((f b (delta r b)).trans (congrArg (fun n => square (delta r b)+4*(b*n)) h))

theorem powerGap {x y d : Nat} (h : x = y+d) (k : Nat) :
    x^(k+1) ≤ y^(k+1) + (k+1)*(d*x^k) := by
  induction k with
  | zero =>
    rw [Nat.pow_zero,Nat.mul_one,Nat.one_mul]
    exact Nat.le_of_eq (by rw [Nat.pow_succ,Nat.pow_succ,Nat.pow_zero,Nat.pow_zero,Nat.one_mul,Nat.one_mul,h])
  | succ k ih =>
    have p : y ≤ x := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq h.symm)
    have a := Nat.mul_le_mul_right x ih
    rw [Rank.addProduct,Rank.reassoc (k+1),Rank.reassoc d,← Nat.pow_succ] at a
    have l := Nat.mul_le_mul_right d (Nat.pow_le_pow_of_le_left p (k+1))
    rw [Nat.mul_comm (x^(k+1)) d] at l
    have t : y^(k+1)*x = y^(k+1)*y+y^(k+1)*d := by
      rw [← Nat.mul_add,← h]
    rw [t,Nat.add_right_comm] at a
    rw [Nat.pow_succ x (k+1),Nat.pow_succ y (k+1),Nat.succ_mul (k+1),← Nat.add_assoc]
    exact Nat.le_trans a (Nat.add_le_add_left l _)

#print axioms squareGap
#print axioms powerGap
end SatReview.Gen.Hist

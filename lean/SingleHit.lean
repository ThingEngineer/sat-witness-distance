import MatrixMoments
namespace SatReview.Gen.Hist
open Names
def bonus (W a : Nat) := if W ≤ 4*square a then 1 else 2

theorem hitPoint (W a : Nat) :
    12*(W*square a) + 36*(square W*bonus W a) ≤ square (square a)+75*square W := by
  cases Nat.lt_or_ge (4*square a) W with
  | inl l =>
    have e := Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left W (Nat.le_of_lt l))
    rw [rotateProduct W 4,← Rank.reassoc 3 4] at e
    unfold bonus
    rw [if_neg (Nat.not_le_of_gt l),Nat.mul_comm (square W) 2,← Rank.reassoc 36]
    refine Nat.le_trans (Nat.add_le_add_right e _) ?_
    have g : 3*(W*W)+72*square W = 75*square W := (Rank.addProduct 3 72 (square W)).symm
    rw [show 36*2=72 from rfl,g]
    exact Nat.le_add_left _ _
  | inr g =>
    have u := young (6*W) (square a)
    unfold linear at u
    rw [Nat.mul_comm (square a),Rank.reassoc 6,← Rank.addProduct 6 6,sqScale] at u
    unfold bonus
    rw [if_pos g,Nat.mul_one]
    have l : 12*(W*square a) ≤ square (square a)+36*square W := by
      rw [Nat.add_comm]
      exact u
    have q := Nat.add_le_add_right l (36*square W)
    rw [Nat.add_assoc,← Rank.addProduct] at q
    exact Nat.le_trans q (Nat.add_le_add_left (Nat.mul_le_mul_right _
      (show 36+36 ≤ 75 from by decide)) _)

theorem bonusZero (a : Nat) : bonus 0 a = 1 := if_pos (Nat.zero_le _)

def rowBonus (w : Coeff) (d : Nat) (z : Nat → Bool) :=
  bonus (coeffSize d w) (projection (fun i _ => z i) d w 0)

theorem bonusAlgebra {B W N : Nat} (p : 0 < W)
    (h : 12*(W*(W*N)) + 36*(square W*B) ≤ 5*(square W*N) + 75*square W*N) :
    9*B ≤ 17*N := by
  rw [← Rank.reassoc W,Rank.reassoc 75,← Rank.addProduct] at h
  have e : (5+75)*(square W*N) = 12*(W*W*N)+68*(square W*N) :=
    Rank.addProduct 12 68 _
  rw [e] at h
  have u := plusCancel h
  rw [rotateProduct 36,rotateProduct 68] at u
  have g := Nat.le_of_mul_le_mul_left u (Nat.mul_pos p p)
  have q : 4*(9*B) ≤ 4*(17*N) := by rw [← Rank.reassoc,← Rank.reassoc]; exact g
  exact Nat.le_of_mul_le_mul_left q (by decide)

theorem bonusAverage {d K : Nat} {w : Coeff} (h : direction d K w) :
    9*(rowCount d).total (rowBonus w d) ≤ 17*cardinal (rowCount d) := by
  let μ := rowCount d
  let W := coeffSize d w
  cases Nat.lt_or_ge 0 W with
  | inr g =>
    have e := Nat.le_antisymm g (Nat.zero_le _)
    have a (z : Nat → Bool) : rowBonus w d z = 1 := by
      unfold rowBonus
      rw [show coeffSize d w = 0 from e,bonusZero]
    rw [totalEq _ _ _ a]
    exact Nat.mul_le_mul_right _ (show 9 ≤ 17 from by decide)
  | inl p =>
    have v := μ.mono (fun z => 12*(W*rowSquare w d z) + 36*(square W*rowBonus w d z))
      (fun z => square (rowSquare w d z) + 75*square W)
      (fun z => hitPoint W (projection (fun i _ => z i) d w 0))
    rw [μ.add,μ.add,totalScale,totalScale μ W,totalScale μ 36,totalScale μ (square W),
      totalConst] at v
    have q : μ.total (rowSquare w d) = W*cardinal μ := secondExact h
    rw [q] at v
    exact bonusAlgebra p (Nat.le_trans v (Nat.add_le_add_right (fourthUpper h) _))

#print axioms hitPoint
#print axioms bonusZero
#print axioms bonusAlgebra
#print axioms bonusAverage
end SatReview.Gen.Hist

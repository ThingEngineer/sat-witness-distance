import NetScale
namespace SatReview.Gen.Hist
open Names
variable {d H n W V S T M Q R : Nat}

theorem netLower (dp : 0 < d) (m : square M ≤ W)
    (a : square (1000*d)*W ≤ 2*(square H*V + square d*W))
    (b : H*T ≤ 1000*d*S+n*(d*M))
    (c : square n * V ≤ square (32*T)) :
    square n * W ≤ square (100*S) := by
  have e : square (H*T) ≤ 2*(1000000*(square d*square S)+square d*(square n*W)) := by
    have h := Nat.le_trans (squareLe b) (sqPair _ _)
    rw [sqScale (1000*d),scaleK,Rank.reassoc 1000000,sqScale n,sqScale d,rotateProduct (square n)] at h
    exact Nat.le_trans h (Nat.mul_le_mul_left _ (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ m)) _))
  have u := Nat.mul_le_mul_left (square H) c
  rw [rotateProduct, sqScale 32,rotateProduct (square H) (square 32),← sqScale H] at u
  have v := Nat.le_trans u (Nat.mul_le_mul_left _ e)
  have g := Nat.mul_le_mul_left (square n) a
  rw [scaleK,Rank.reassoc 1000000,rotateProduct _ 1000000,rotateProduct (square n) (square d),
    rotateProduct (square n) 2,Nat.mul_add (square n),rotateProduct (square n) (square d)] at g
  have l := Nat.le_trans g (Nat.mul_le_mul_left 2 (Nat.add_le_add_right v _))
  have t := absorbFirst (x:=square d*(square n*W)) (y:=square d*square S) l
  rw [rotateProduct 10000] at t
  rw [sqScale]
  exact Nat.le_of_mul_le_mul_left t (Nat.mul_pos dp dp)

theorem netUpper (dp : 0 < d) (m : square M ≤ W)
    (a : square H*V ≤ 2*(square (1000*d)*W + square d*W))
    (b : square (1000*d)*Q ≤ 2*(square H*R + n*square (d*M)))
    (c : R ≤ 16*(n*V)) :
    Q ≤ 100*(n*W) := by
  rw [scaleK,Rank.reassoc] at a
  have u := Nat.mul_le_mul_left (square H) c
  rw [rotateProduct,rotateProduct (square H) n] at u
  have v := Nat.le_trans u (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ a))
  rw [rotateProduct n 2,Nat.mul_add n,rotateProduct n 1000000] at v
  have g := Nat.mul_le_mul_left n (Nat.mul_le_mul_left (square d) m)
  rw [sqScale d M] at b
  have h := Nat.le_trans b (Nat.mul_le_mul_left 2 (Nat.add_le_add v g))
  have r := Nat.le_trans h absorbSecond
  rw [scaleK,Rank.reassoc,rotateProduct n (square d),rotateProduct 100,
    rotateProduct 100 (square d)] at r
  have l := Nat.le_of_mul_le_mul_left r (by decide)
  exact Nat.le_of_mul_le_mul_left l (Nat.mul_pos dp dp)

#print axioms netLower
#print axioms netUpper
end SatReview.Gen.Hist

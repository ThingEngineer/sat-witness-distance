import HashSquare
namespace SatReview.Gen.Hist.Iso
open Names
theorem eighthSlack {N w : Nat} (lo : N ≤ 4*w) (hi : 2*w ≤ N) :
    8*(w*(N+w)) + square N ≤ 8*(2*(N*w)) := by
  have a := Nat.mul_le_mul_left N lo
  rw [rotateProduct] at a
  have b := Nat.mul_le_mul_left w hi
  rw [rotateProduct,Nat.mul_comm w N] at b
  have c := Nat.mul_le_mul_left 4 b
  rw [← Rank.reassoc] at c
  rw [Nat.mul_add w,Nat.mul_comm w N,Nat.mul_add, Nat.add_assoc]
  have e : 8*(N*w) + (4*(N*w)+4*(N*w)) = 8*(2*(N*w)) := by
    rw [← Rank.addProduct,← Rank.addProduct,← Rank.reassoc 8 2]
  exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add c a) _) (Nat.le_of_eq e)

theorem eighth {N w t m s i : Nat} (pos : 0 < N) (lo : N ≤ 4*w) (hi : 2*w ≤ N)
    (mean : N*m = w*t) (sq : square N*s ≤ w*(N+w)*t) (one : 2*m ≤ i+s) :
    t ≤ 8*i := by
  have h := Nat.mul_le_mul_right t (eighthSlack lo hi)
  have a := Nat.mul_le_mul_left (square N) one
  rw [square,rotateProduct _ 2,Rank.reassoc N N,mean,Nat.mul_add] at a
  have z := Nat.mul_le_mul_left 8 a
  rw [Nat.mul_add 8] at z
  rw [Rank.addProduct,Rank.reassoc 8,Rank.reassoc 8,Rank.reassoc 2,Rank.reassoc N] at h
  have k := Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 8 sq) (square N*t))
    (Nat.le_trans h z)
  rw [Nat.add_comm (8*(N*N*i))] at k
  have j := plusCancel k
  rw [rotateProduct 8] at j
  exact Nat.le_of_mul_le_mul_left j (Nat.mul_pos pos pos)

theorem isolationRate {n j : Nat} {f : Nat → Nat} (a : bounded n f)
    (lo : 2^j ≤ 4*sumFirst f (2^n)) (hi : 2*sumFirst f (2^n) ≤ 2^j) :
    tapes (hashBits n j) ≤ 8*coinTotal (hashBits n j) (fun b => bit (isolated n j f b)) :=
  eighth (powPos j) lo hi (keptMean n j f) (keptSquare a j) (singletonAverage n j f)
#print axioms eighthSlack
#print axioms eighth
#print axioms isolationRate
end SatReview.Gen.Hist.Iso

import ScoreAssembly
namespace SatReview.Gen.Hist
open Names
def totalFourth (f : Nat → Nat) (bs : Nat → Box) (n : Nat) :=
  sumFirst (fun i => square (square (mixed f (bs i)))) n

theorem fourthPoint (N g W : Nat) (f : Nat → Nat) (b : Box)
    (h : 4*square (four g) ≤ W) :
    36*W*square (mixed f b) ≤ 9*square W +
      (square (square (mixed f b)) + (324*square W)*hits N g f b) := by
  cases e : hits N g f b with
  | zero =>
    have u : hits N g f b = 0 := e
    have v := Nat.le_trans (Nat.mul_le_mul_left 4 (squareLe (quietBox u))) h
    apply Nat.le_trans _ (Nat.le_add_right _ _)
    have t := Nat.mul_le_mul_left (9*W) v
    rw [← Rank.reassoc, Nat.mul_comm (9*W) 4, ← Rank.reassoc 4 9,Rank.reassoc 9 W W] at t
    exact t
  | succ k =>
    have a := young (18*W) (square (mixed f b))
    rw [linear,Nat.mul_comm (square (mixed f b)),← Rank.addProduct,← Rank.addProduct,
      sqScale,Nat.add_comm (square 18 * square W)] at a
    rw [Nat.mul_succ]
    exact Nat.le_trans a (Nat.le_trans (Nat.add_le_add_left (Nat.le_add_left _ _) _)
      (Nat.le_add_left _ _))

theorem fourthSum (N g W : Nat) (f : Nat → Nat) (bs : Nat → Box) (n : Nat)
    (h : 4*square (four g) ≤ W) :
    36*W*sqTotal f bs n ≤ n*(9*square W) +
      (totalFourth f bs n + (324*square W)*hitTotal N g f bs n) := by
  have t := firstMono _ _ n (fun i _ => fourthPoint N g W f (bs i) h)
  rw [scaleSum,addSums,addConst,addSums,scaleSum] at t
  exact t

theorem fourthHits {g W n : Nat} {f : Nat → Nat} {bs : Nat → Box} (N : Nat)
    (p : 0 < W) (h : 4*square (four g) ≤ W)
    (e : sqTotal f bs n = n*W) (k : totalFourth f bs n ≤ n*(9*square W)) :
    n ≤ 18*hitTotal N g f bs n := by
  have a := fourthSum N g W f bs n h
  rw [e,rotateProduct (36*W),Rank.reassoc 36 W W] at a
  have t := Nat.le_trans a (Nat.add_le_add_left (Nat.add_le_add_right k _) _)
  let x := 18*square W
  have v : 36*(W*W) = 9*square W + (9*square W + x) := by
    dsimp only
    rw [← Rank.addProduct,← Rank.addProduct]
    rfl
  rw [v,Nat.mul_add,Nat.mul_add] at t
  have r := plusCancel (plusCancel t)
  rw [Nat.mul_comm n] at r
  have xp : 0 < x := Nat.mul_pos (by decide) (Nat.mul_pos p p)
  refine Nat.le_of_mul_le_mul_left ?_ xp
  rw [← Rank.reassoc x 18,Nat.mul_comm x 18]
  dsimp only
  rw [← Rank.reassoc 18 18]
  exact r

theorem spreadFourth {g W m n : Nat} {f : Nat → Nat}
    (hm : 0 < m) (hn : 0 < n) (p : 0 < W) (h : 4*square (four g) ≤ W)
    (e : sqTotal f (rectangle (m*n) n) ((m*n)*(m*n)) = (m*n)*(m*n)*W)
    (k : totalFourth f (rectangle (m*n) n) ((m*n)*(m*n)) ≤ (m*n)*(m*n)*(9*square W)) :
    spread (addresses (m*n)) f g 72 := by
  apply spreadByCenters
  intro N
  have t := fourthHits N p h e k
  rw [balancedHits (rectBalance m n hm hn),fourMul,rotateProduct 18 (m*n),
    ← Rank.reassoc 18 4] at t
  exact Nat.le_of_mul_le_mul_left t (Nat.mul_pos hm hn)
#print axioms fourthPoint
#print axioms fourthSum
#print axioms fourthHits
#print axioms spreadFourth
end SatReview.Gen.Hist

import FixedBlock
namespace SatReview.Gen.Hist
open Names
variable {D d s L h : Nat} {b : Block}

theorem scaleLower (p : 20 ≤ s) (hp : 0 < h) : 1048576 ≤ (2^s)^h := by
  have u := Nat.pow_le_pow_of_le_right (powPos s) hp
  have e : (2^s)^1 = 2^s := Nat.one_mul _
  rw [e] at u
  exact Nat.le_trans (powMono p) u

theorem repeatDimension (r : SizedBlock b s L) (h : Nat) :
    tensorWidth (repeated b h) = ((2^s)^h)^L := by
  rw [(repeatShape _ _).right.left,r.cols,powerRepeat (2^s) L h,powerRepeat (2^s) h L,Nat.mul_comm L h]

theorem constantScale (p : 20 ≤ s) (h : Nat) (b : Block) :
    100^(repeated b h).length * 100^(repeated b h).length ≤ ((2^s)^h)^2 := by
  have l : 100 ≤ 2^s := Nat.le_trans (show 100 ≤ 2^20 from by decide) (powMono p)
  have u := Nat.pow_le_pow_of_le_left l h
  rw [(repeatShape _ _).left]
  have g (n : Nat) : n^2 = n*n := by rw [Nat.pow_succ,Nat.pow_succ,Nat.pow_zero,Nat.one_mul]
  rw [g]
  exact Nat.mul_le_mul u u

theorem scaleSlack (p : 1048576 ≤ D) (lp : 18 ≤ L) :
    2*((2*D^2)*four (D^15)) ≤ D^L := by
  have u := Nat.le_trans (show 16 ≤ 1048576 from by decide) p
  have v := Nat.mul_le_mul_right (D^17) u
  rw [fourMul,mulPair 2 _ 4,← Rank.reassoc 2,← powerSum]
  have q := Nat.pow_le_pow_of_le_right
    (Nat.lt_of_lt_of_le (show 0 < 1048576 from by decide) p) lp
  rw [Nat.pow_succ D 17,Nat.mul_comm _ D] at q
  exact Nat.le_trans v q

theorem totalMargin (p : 1048576 ≤ D) (t : d ≤ D) :
    2*(1260*(d*(D^10+D^10)*(D*(D*D)))) ≤ D^15 := by
  have h := Nat.mul_le_mul_right (D^10+D^10) t
  have u := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left 1260
    (Nat.mul_le_mul_right (D*(D*D)) h))
  refine Nat.le_trans u ?_
  have e : D^1 = D := Nat.one_mul _
  have w : D*(D*D) = D^3 := by
    rw [Nat.pow_succ D 2,Nat.pow_succ D 1,e,Rank.reassoc]
  have l : D*D^10 = D^11 := by rw [Nat.pow_succ D 10,Nat.mul_comm]
  rw [w,← twiceN,rotateProduct D 2,l,Rank.reassoc 2 (D^11),← powerSum,
    ← Rank.reassoc 1260,← Rank.reassoc 2,Nat.pow_succ D 14,Nat.mul_comm _ D]
  exact Nat.mul_le_mul_right _ (Nat.le_trans (show 5040 ≤ 1048576 from by decide) p)

#print axioms scaleLower
#print axioms repeatDimension
#print axioms constantScale
#print axioms scaleSlack
#print axioms totalMargin
end SatReview.Gen.Hist

import BonusProduct
namespace SatReview.Gen.Hist
open Names
def missesNet (w : Coeff) (d n : Nat) (u : Draw) :=
  if n ≤ 16*goodRows w d n u then 0 else 1

theorem fewHits (w : Coeff) (d k : Nat) (u : Draw) :
    2^(60*k)*missesNet w d (64*k) u ≤ productSeq (rowBonus w d) (64*k) u := by
  unfold missesNet
  cases Nat.lt_or_ge (16*goodRows w d (64*k) u) (64*k) with
  | inr g => rw [if_pos g,Nat.mul_zero]; exact Nat.zero_le _
  | inl l =>
    rw [if_neg (Nat.not_le_of_gt l),Nat.mul_one]
    let t := goodRows w d (64*k) u
    have e : 16*t ≤ 16*(4*k) := by rw [← Rank.reassoc]; exact Nat.le_of_lt l
    have p := Nat.le_of_mul_le_mul_left e (by decide)
    have q := Nat.add_le_add_right p (60*k)
    rw [← Rank.addProduct] at q
    have h := Nat.pow_le_pow_of_le_right (show 0 < 2 from by decide) q
    rw [powerSum] at h
    exact Nat.le_of_mul_le_mul_left (Nat.le_trans h
      (Nat.le_of_eq (bonusCount w d (64*k) u).symm)) (powPos _)

theorem blockFactor (k : Nat) : 2^k*17^(64*k) ≤ 9^(64*k)*2^(60*k) := by
  have e := Nat.pow_le_pow_of_le_left (show 2*17^64 ≤ 9^64*2^60 from by decide) k
  rw [powerTimes,powerTimes,powerRepeat 17,powerRepeat 9,powerRepeat 2] at e
  exact e

theorem lowerTail {w : Coeff} {d K : Nat} (h : direction d K w) (k : Nat) :
    let n := 64*k
    2^k*(matrixSpace d n).total (missesNet w d n) ≤ cardinal (matrixSpace d n) := by
  intro n
  let μ := matrixSpace d n
  have a := μ.mono _ _ (fewHits w d k)
  have e : μ.total (productSeq (rowBonus w d) n) = ((rowCount d).total (rowBonus w d))^n :=
    productAverage (rowCount d) (fun _ => false) _ n
  rw [totalScale,e] at a
  have b := Nat.pow_le_pow_of_le_left (bonusAverage h) n
  rw [powerTimes,powerTimes] at b
  have c := Nat.le_trans (Nat.mul_le_mul_left (9^n) a) b
  have g := Nat.le_trans (Nat.mul_le_mul_left (2^k) c)
    (by rw [← Rank.reassoc (2^k)]; exact Nat.mul_le_mul_right _ (blockFactor k) :
      2^k*(17^n*cardinal (rowCount d)^n) ≤ (9^n*2^(60*k))*cardinal (rowCount d)^n)
  rw [← Rank.reassoc (9^n),rotateProduct (2^k)] at g
  have q := Nat.le_of_mul_le_mul_left g
    (Nat.mul_pos (powerPositive (show 0 < 9 from by decide) _) (powPos _))
  exact Nat.le_trans q (Nat.le_of_eq (repeatCard (rowCount d) (fun _ => false) n).symm)

#print axioms fewHits
#print axioms blockFactor
#print axioms lowerTail
end SatReview.Gen.Hist

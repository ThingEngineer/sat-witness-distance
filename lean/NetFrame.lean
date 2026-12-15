import NetTransfer
namespace SatReview.Gen.Hist
open Names
def netPassed (X : SignTable) (n d : Nat) :=
  ∀ w, inBox d (1000*d) w →
    square n * coeffSize d w ≤ square (32*sumFirst (projection X d w) n) ∧
    normN n (projection X d w) ≤ 16*(n*coeffSize d w)

theorem netFrame {X : SignTable} {n d : Nat} (p : 0 < d) (test : netPassed X n d) :
    frameBound 100 n d X := by
  intro w
  cases extremeCoeff w d with
  | intro M h =>
    let K := 1000*d
    let v := rounded w K M
    have u := test v (roundBox h.right K)
    have t := roundNorm w d K M h.left
    have a : (M+1)*sumFirst (projection X d v) n ≤
        K*sumFirst (projection X d w) n + n*(d*M) :=
      sumApprox (fun i _ => (projectNear X d w K M i).right)
    have b : square K * normN n (projection X d w) ≤
        2*(square (M+1)*normN n (projection X d v) + n*square (d*M)) :=
      normApprox (fun i _ => (projectNear X d w K M i).left)
    have g := netUpper p h.left t.right b u.right
    exact ⟨netLower p h.left t.left a u.left,
      Nat.le_trans g (Nat.mul_le_mul_right _ (show 100 ≤ square 100 from by decide))⟩

def isHit (W a : Nat) := if W ≤ 4*square a then 1 else 0

theorem twoHits (W a b : Nat) : W*(isHit W a*isHit W b) ≤ 4*(a*b) := by
  unfold isHit
  cases Nat.lt_or_ge (4*square a) W with
  | inl h =>
    rw [if_neg (Nat.not_le_of_gt h),Nat.zero_mul,Nat.mul_zero]
    exact Nat.zero_le _
  | inr h =>
    cases Nat.lt_or_ge (4*square b) W with
    | inl k =>
      rw [if_neg (Nat.not_le_of_gt k),Nat.mul_zero,Nat.mul_zero]
      exact Nat.zero_le _
    | inr k =>
      rw [if_pos h,if_pos k,Nat.mul_one]
      apply unSquare
      rw [sqScale,sqScale]
      have e := Nat.mul_le_mul h k
      rw [mulPair] at e
      exact e

theorem hitSumBound (n W : Nat) (f : Nat → Nat)
    (h : n ≤ 16*sumFirst (fun j => isHit W (f j)) n) :
    square n * W ≤ square (32*sumFirst f n) := by
  let y := fun j => isHit W (f j)
  have e : W*square (sumFirst y n) ≤ 4*square (sumFirst f n) := by
    unfold square
    rw [← sumProduct,← sumProduct,← scaleSum,← scaleSum]
    apply firstMono
    intro i _
    dsimp only
    rw [← scaleSum,← scaleSum]
    exact firstMono _ _ _ (fun j _ => twoHits _ _ _)
  have l := Nat.mul_le_mul_left W (squareLe h)
  rw [sqScale,rotateProduct W] at l
  have g := Nat.le_trans l (Nat.mul_le_mul_left _ e)
  rw [Nat.mul_comm W,← Rank.reassoc] at g
  rw [sqScale]
  exact g

#print axioms netFrame
#print axioms twoHits
#print axioms hitSumBound
end SatReview.Gen.Hist

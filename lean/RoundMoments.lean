import RoundCoeff
namespace SatReview.Gen.Hist
open Names
theorem normApprox {d K H r : Nat} {f g : Nat → Nat}
    (h : ∀ i, i < d → K*f i ≤ H*g i + r) :
    square K*normN d f ≤ 2*(square H*normN d g + d*square r) := by
  unfold normN
  rw [← scaleSum,← scaleSum,← addConst (square r) d,← addSums,← scaleSum]
  apply firstMono
  intro i l
  have e := Nat.le_trans (squareLe (h i l)) (sqPair _ _)
  rw [sqScale,sqScale] at e
  exact e

theorem sumApprox {d K H r : Nat} {f g : Nat → Nat}
    (h : ∀ i, i < d → K*f i ≤ H*g i + r) :
    K*sumFirst f d ≤ H*sumFirst g d + d*r := by
  rw [← scaleSum,← scaleSum,← addConst,← addSums]
  exact firstMono _ _ _ h

theorem roundNorm (w : Coeff) (d K M : Nat) (h : square M ≤ coeffSize d w) :
    let W := coeffSize d w
    let V := square (M+1)*coeffSize d (rounded w K M)
    square K*W ≤ 2*(V+square d*W) ∧ V ≤ 2*(square K*W + square d*W) := by
  have t : d ≤ square d := by
    cases d with
    | zero => exact Nat.le_refl _
    | succ d =>
      have g := Nat.mul_le_mul_right (d+1) (Nat.succ_le_succ (Nat.zero_le d))
      rw [Nat.one_mul] at g
      exact g
  have g := Nat.mul_le_mul t h
  let f := fun i => delta (w i true) (w i false)
  let v := rounded w K M
  let q := fun i => delta (v i true) (v i false)
  exact ⟨Nat.le_trans (normApprox (f:=f) (g:=q) (d:=d)
    (fun i _ => (coeffNear w K M i).left)) (Nat.mul_le_mul_left _ (Nat.add_le_add_left g _)),
    Nat.le_trans (normApprox (f:=q) (g:=f) (d:=d)
      (fun i _ => (coeffNear w K M i).right)) (Nat.mul_le_mul_left _ (Nat.add_le_add_left g _))⟩

#print axioms normApprox
#print axioms sumApprox
#print axioms roundNorm
end SatReview.Gen.Hist

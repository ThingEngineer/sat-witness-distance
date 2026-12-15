import RoundingLaw
namespace SatReview.Gen.Hist
open Names
def rounded (w : Coeff) (K M i : Nat) (b : Bool) := K*pureCoeff w i b/(M+1)
def residueC (w : Coeff) (K M i : Nat) (b : Bool) := K*pureCoeff w i b%(M+1)
def inBox (d K : Nat) (w : Coeff) := ∀ i, i < d → ∀ b, w i b ≤ K

theorem roundBox {w : Coeff} {d M : Nat}
    (hi : ∀ i, i < d → delta (w i true) (w i false) ≤ M) (K : Nat) :
    inBox d K (rounded w K M) := by
  intro i l b
  have u := Nat.mul_le_mul_left K (Nat.le_trans (trimPair w i b).right (hi i l))
  have e := qrDecomp (K*pureCoeff w i b) (M+1)
  have p := Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq e)
  have r : K*M ≤ (M+1)*K := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (Nat.le_succ _)
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans (Nat.le_trans p u) r) (Nat.zero_lt_succ _)

theorem roundEq (w : Coeff) (K M i : Nat) (b : Bool) :
    K*w i b = ((M+1)*rounded w K M i b + residueC w K M i b) + K*removePair w i := by
  have e : (M+1)*rounded w K M i b + residueC w K M i b = K*pureCoeff w i b :=
    (Nat.add_comm _ _).trans (qrDecomp _ _)
  rw [e,← Nat.mul_add,(trimPair w i b).left]

theorem residueBound (w : Coeff) (K M i : Nat) (b : Bool) : residueC w K M i b ≤ M :=
  Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.zero_lt_succ M))

theorem gapAtMost {a b M : Nat} (h : a ≤ M) (g : b ≤ M) : delta a b ≤ M :=
  underDelta (Nat.le_trans h (Nat.le_add_left _ _)) (Nat.le_trans g (Nat.le_add_left _ _))

theorem coeffNear (w : Coeff) (K M i : Nat) :
    Near (K*delta (w i true) (w i false))
      ((M+1)*delta (rounded w K M i true) (rounded w K M i false)) M := by
  rw [← deltaScale,← deltaScale,roundEq w K M i true,roundEq w K M i false,deltaShift]
  exact nearGrow (perturb _ _ _ _)
    (gapAtMost (residueBound _ _ _ _ _) (residueBound _ _ _ _ _))

theorem sideEq (X : SignTable) (d : Nat) (w : Coeff) (K M t : Nat) (b : Bool) :
    K*projectSide X d w t b =
      ((M+1)*projectSide X d (rounded w K M) t b + projectSide X d (residueC w K M) t b) +
      sumFirst (fun i => K*removePair w i) d := by
  unfold projectSide
  rw [← scaleSum,← scaleSum,← addSums,← addSums]
  exact sumCongr _ _ _ (fun i _ => roundEq w K M i (b == X i t))

theorem projectNear (X : SignTable) (d : Nat) (w : Coeff) (K M t : Nat) :
    Near (K*projection X d w t) ((M+1)*projection X d (rounded w K M) t) (d*M) := by
  have le (b : Bool) : projectSide X d (residueC w K M) t b ≤ d*M := by
    rw [← addConst]
    exact firstMono _ _ _ (fun i _ => residueBound _ _ _ i _)
  unfold projection
  rw [← deltaScale,← deltaScale,sideEq X d w K M t true,sideEq X d w K M t false,deltaShift]
  exact nearGrow (perturb _ _ _ _) (gapAtMost (le _) (le _))

#print axioms roundBox
#print axioms roundEq
#print axioms residueBound
#print axioms gapAtMost
#print axioms coeffNear
#print axioms sideEq
#print axioms projectNear
end SatReview.Gen.Hist

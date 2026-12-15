import VotingClock
namespace SatReview.Gen.Hist
open Names
variable {d : Input} {p : Chance}

theorem gatherSame (f g : Nat → Bool) (h : ∀ i, f i = g i) (i k : Nat) :
    gather f i k = gather g i k := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih => rw [gather,gather,h,ih]

theorem markPairs (o : LayoutOK d) (z : Word (owners d).length) :
    sumFirst (fun i => bit (marks d z i)) (2^d.r) = extremes errorCap d z := by
  have u (i : Nat) : (!(marks d z i)) = cut cachedLoss (cutoffLoss errorCap) d z i := by
    unfold marks cut cutoffLoss
    cases Nat.lt_or_ge ((owners d).length + errorCap d) (cachedLoss d z i) with
    | inl t => rw [decide_eq_true t,decide_eq_false (Nat.not_le_of_gt t)]; rfl
    | inr t => rw [decide_eq_false (fun a => Nat.not_le_of_gt a t),decide_eq_true t]; rfl
  have h := tallyKeep (2^d.r) (marks d z)
  rw [gatherSame _ _ u] at h
  rw [← exactDeleted o errorCap z]
  exact (Rank.subtractPrefix _ _).symm.trans
    (congrArg (fun j => j-(selected (cut cachedLoss (cutoffLoss errorCap)) d z).length) h)

theorem rateSlack (p : Chance) :
    2*(markMean p+1)+1 + 1 ≤ markScale p := by
  have h := Nat.mul_le_mul_left 2 (rateSpace p)
  rw [Nat.mul_succ,← twiceN p.den,← Rank.reassoc 2 2] at h
  exact h

def smallBallBound (p : Chance) (d : Input) :=
  ∀ z, 2^(d.r-1) + markScale p*extremes errorCap d z ≥ markScale p * 2^(d.r-1)

theorem fromSmallBall (o : LayoutOK d) (h : smallBallBound p d) : markMass p d := by
  intro z
  rw [markPairs o z,periodSize o,rotateProduct,Rank.reassoc]
  apply Nat.mul_le_mul_left
  have a := Nat.mul_le_mul_right (2^(d.r-1)) (rateSlack p)
  rw [Nat.succ_mul,Nat.add_comm] at a
  exact plusCancel (Nat.le_trans a (h z))

def smallBallFamily (p : Chance) (base : Input) :=
  ∀ x, shrinking p base x → threshold base ≤ x.snd → smallBallBound p (atStage base x)

theorem enoughMass {base : Input} (o : LayoutOK base) (h : smallBallFamily p base) :
    perWordMass p base :=
  fun x a l => fromSmallBall (stageLayout o x) (h x a l)
#print axioms gatherSame
#print axioms markPairs
#print axioms rateSlack
#print axioms fromSmallBall
#print axioms enoughMass
end SatReview.Gen.Hist

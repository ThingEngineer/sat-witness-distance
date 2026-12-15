import RootAxes
namespace SatReview.Gen.Hist
open Names
theorem rootAlloc (n : Nat) : rooted (allocate n) := by
  unfold allocate
  apply rootReset
  apply rootSeq
  · apply rootSteps
    intro _ _
    apply rootSeq rootLabel
    exact fun _ => rootDone _
  intro bs
  apply rootSeq (rootLabel)
  intro v0
  apply rootSeq (rootLabel)
  intro v1
  exact rootDone _

theorem rootForce (x : Wire) : rooted (force x) := rootStatic (fun _ => rfl)
theorem rootCompile (q : Input) : rooted (compile q) := by
  unfold compile
  apply rootSeq (rootAlloc _)
  intro inp
  dsimp only
  apply rootSeq (rootForce _)
  intro _
  apply rootSeq (rootForce _)
  intro _
  apply rootSeq (rootPlus _ _ _ _ _)
  intro v2
  apply rootSeq (rootForce _)
  intro _
  apply rootSeq (rootHistory _ _ _ _ _)
  intro v4
  apply rootSeq (rootSource _ _ _)
  intro v5
  apply rootSeq (rootForce _)
  intro _
  exact rootScoring _ _ _

theorem anchorFour (q : Input) : 4 ≤ bill (byKey 0) (record q).rows := by
  have lead : ∀ n i, 4 ≤ bill (byKey 0) (allocate n i).rows := by
    intro n i
    unfold allocate resetCost seqB
    dsimp only
    rw [billJoin]
    apply Nat.le_trans _ (Nat.le_add_left _ _)
    apply thirdTwice <;> rfl
  have split (p : Build (Constants × Bus) (4*((q.extra+1)+1)))
      {k : Nat} (f : Constants × Bus → Build Signals k)
      (u : 4 ≤ bill (byKey 0) (p 1).rows) : 4 ≤ bill (byKey 0) (seqB p f 1).rows := by
    unfold seqB
    dsimp only
    rw [billJoin]
    exact Nat.le_trans u (Nat.le_add_right _ _)
  unfold record compile
  apply split
  exact lead _ _
#print axioms rootAlloc
#print axioms rootForce
#print axioms rootCompile
#print axioms anchorFour
end SatReview.Gen.Hist

import AnchorSeeds
namespace SatReview.Gen.Hist
open Names
theorem rootBinary (f : Op2) (x y : Wire) : rooted (binary f x y) := by
  unfold binary
  apply rootSeq rootLabel
  intro z
  exact rootStatic (fun _ => rfl)

theorem rootFull (x y z : Wire) : rooted (full x y z) := by
  unfold full
  apply rootSeq (rootBinary _ _ _)
  intro a
  apply rootSeq (rootBinary _ _ _)
  intro b
  apply rootSeq (rootBinary _ _ _)
  intro c
  apply rootSeq (rootBinary _ _ _)
  intro v
  apply rootSeq (rootBinary _ _ _)
  exact fun _ => rootDone _

theorem rootMux (x y z : Wire) : rooted (muxBit x y z) := by
  unfold muxBit
  apply rootSeq (rootBinary _ _ _)
  intro u
  apply rootSeq (rootBinary _ _ _)
  exact fun _ => rootBinary _ _ _

theorem rootPlus (p : Constants) (w : Nat) (x y : Bus) (s : Bool) : rooted (plus p w x y s) := by
  unfold plus
  apply rootSeq
  · apply rootSteps
    intro j a
    unfold adderStep
    apply rootSeq (rootFull _ _ _)
    exact fun _ => rootDone _
  · exact fun _ => rootDone _

theorem rootChoose (p : Constants) (w : Nat) (c : Wire) (x y : Bus) : rooted (choose p w c x y) := by
  unfold choose
  apply rootSeq
  · apply rootSteps
    intro j a
    apply rootSeq (rootMux _ _ _)
    exact fun _ => rootDone _
  · exact fun _ => rootDone _

theorem rootDivide (p : Constants) (w b : Nat) (x : Bus) : rooted (divide p w b x) := by
  unfold divide
  apply rootSteps
  intro j a
  unfold divStep
  dsimp only
  apply rootReset
  apply rootSeq (rootPlus _ _ _ _ _)
  intro q
  apply rootSeq (rootChoose _ _ _ _ _)
  exact fun _ => rootDone _

theorem rootTail (p : Constants) (w b t : Nat) (x y : Bus) : rooted (tailSelect p w b t x y) := by
  unfold tailSelect
  apply rootReset
  apply rootSeq (rootPlus _ _ _ _ _)
  intro z
  apply rootSeq (rootPlus _ _ _ _ _)
  exact fun _ => rootChoose _ _ _ _ _

theorem rootSource (p : Constants) (x : Bus) (f : Source) : rooted (checkSource p x f) := by
  unfold checkSource
  apply rootSteps
  intro j a
  unfold clauseStep
  dsimp only
  apply rootSeq (rootBinary _ _ _)
  intro z
  apply rootSeq (rootBinary _ _ _)
  exact fun _ => rootBinary _ _ _
#print axioms rootBinary
#print axioms rootFull
#print axioms rootMux
#print axioms rootPlus
#print axioms rootChoose
#print axioms rootDivide
#print axioms rootTail
#print axioms rootSource
end SatReview.Gen.Hist

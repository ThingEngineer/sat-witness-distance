import ForwardSafe
namespace SatReview.Gen.Hist.VM.Forward
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
theorem majSafe (x y z : Aux) (b : Bool) : safe (majLog x y z b) :=
  fun i => singleOk (x:=.maj x y z i b) True.intro
theorem andSafe (p : Build Aux 0) (u : Logged p) (h : safe u) (xs : Signals) :
    safe (andLog p u xs) := by
  induction xs generalizing p with
  | nil => exact h
  | cons x xs ih =>
    rw [andLog]
    apply ih
    apply Forward.seq h
    exact fun _ => majSafe _ _ _ _
theorem indicatorSafe (xs : Signals) : safe (indicatorLog xs) := by
  cases xs with
  | nil => exact Forward.unit _
  | cons x xs => exact andSafe _ _ (Forward.unit x) xs
theorem writeSafe (xs : Signals) (a : Aux) (row : Bits) :
    safe (Emit.writeLog xs a row) := by
  unfold Emit.writeLog
  apply forSafe
  intro _
  apply Forward.seq
  · intro _
    apply singleOk
    exact True.intro
  intro _ _
  apply singleOk
  exact True.intro
theorem fixedSafe (xs : Signals) (b : Gen.Block) : safe (fixedLog xs b) := by
  unfold fixedLog
  apply Forward.seq
  · apply eachSafe
    intro _ i
    apply singleOk
    exact True.intro
  intro _
  apply Forward.seq
  · apply forSafe
    intro _
    apply Forward.seq (indicatorSafe _)
    exact fun _ => writeSafe _ _ _
  exact fun _ => Forward.unit _
#print axioms majSafe
#print axioms andSafe
#print axioms indicatorSafe
#print axioms writeSafe
#print axioms fixedSafe
end SatReview.Gen.Hist.VM.Forward

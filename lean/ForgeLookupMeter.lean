import ForgeTreeMeter
namespace SatReview.Gen.Hist.VM.Forge
open Names Iso Aff Selector Schedule Query
theorem lookupM (p : Constants) (r : Nat) (xs : Bus) (data : List Nat) :
    Meter (Gen.lookup p r xs data) := by
  unfold Gen.lookup Gen.after
  apply resetM
  apply seqM (selectionM _ _)
  intro io
  apply seqM
  · apply stepM
    exact fun _ _ => seqM (linkM _ _) (fun _ => seqM (dataM _) (fun _ => unitM _))
  · exact fun _ => unitM _

theorem historyM (p : Constants) (w r : Nat) (ms : List MapData) (xs : Bus) :
    Meter (Gen.history p w r ms xs) := by
  unfold Gen.history
  apply stepM
  intro j a
  unfold Gen.restore
  exact seqM (divideM _ _ _ _) (fun _ => seqM (lookupM _ _ _ _) (fun _ => tailM _ _ _ _ _ _))
#print axioms lookupM
#print axioms historyM
end SatReview.Gen.Hist.VM.Forge

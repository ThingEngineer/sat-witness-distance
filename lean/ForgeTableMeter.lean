import ForgeLookupMeter
namespace SatReview.Gen.Hist.VM.Forge
open Names Iso Aff Selector Schedule Query
theorem andM (p : Build Aux 0) (h : Meter p) (xs : Signals) :
    Meter (xs.foldl (fun (a : Build Aux 0) y => seqB a fun z => majority z y (inv root)) p) := by
  induction xs generalizing p with
  | nil => exact h
  | cons _ _ ih => exact ih _ (seqM h (fun _ => majM _ _ _ _))

theorem indicatorM (xs : Signals) : Meter (indicator xs) := by
  cases xs with
  | nil => exact unitM _
  | cons a xs => exact andM _ (unitM a) xs

theorem writeM (xs : Signals) (a : Aux) (row : Bits) : Meter (writeRow xs a row) := by
  unfold writeRow
  apply forMetr
  exact fun _ => seqM (emitM _ _ _) (fun _ => emitM _ _ _)

theorem fixedM (xs : Signals) (b : Gen.Block) : Meter (fixedTable xs b) := by
  unfold fixedTable
  apply seqM
  · exact eachM (fun _ => specialM) _
  intro out
  apply seqM
  · apply forMetr
    exact fun _ => seqM (indicatorM _) (fun _ => writeM _ _ _)
  · exact fun _ => unitM _
#print axioms andM
#print axioms indicatorM
#print axioms writeM
#print axioms fixedM
end SatReview.Gen.Hist.VM.Forge

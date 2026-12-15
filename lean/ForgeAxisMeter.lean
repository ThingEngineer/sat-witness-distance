import ForgeTableMeter
namespace SatReview.Gen.Hist.VM.Forge
open Names Iso Aff Selector Schedule Query
theorem timesM (x y : Aux) : Meter (timesRel x y) :=
  fun i => Nat.add_le_add_left (show 4 ≤ 28 by decide) i

theorem pairsM {f : Aux → Aux → Build Aux 0} (h : ∀ x y, Meter (f x y))
    (xs ys : Signals) : Meter (pairsOf f xs ys) :=
  seqM (eachM (fun x => eachM (h x) ys) xs) (fun _ => unitM _)

theorem axisM (xs : Signals) (b : Axis) : Meter (axisRun xs b) := by
  induction b generalizing xs with
  | nil => exact unitM _
  | cons a bs ih =>
    rw [axisRun]
    apply seqM (fixedM _ _)
    intro u
    cases h : bs.isEmpty with
    | true => exact unitM _
    | false => exact seqM (ih _) (fun _ => pairsM timesM _ _)

theorem terminalsM (xs : Signals) (b : Pairs) : Meter (terminals xs b) := by
  induction b generalizing xs with
  | nil => exact unitM _
  | cons a bs ih =>
    cases a
    rw [terminals]
    apply seqM (axisM _ _)
    intro u
    apply seqM (axisM _ _)
    intro v
    apply seqM
    · apply pairsM
      exact fun _ _ => majM _ _ _ true
    · exact fun _ => seqM (ih _) (fun _ => unitM _)

theorem scoringM (xs : Bus) (r : Nat) (ps : Pairs) : Meter (scoring xs r ps) := by
  unfold scoring
  apply seqM
  · apply stepM
    exact fun _ _ => seqM (convertM _) (fun _ => unitM _)
  · exact fun _ => terminalsM _ _
#print axioms timesM
#print axioms pairsM
#print axioms axisM
#print axioms terminalsM
#print axioms scoringM
end SatReview.Gen.Hist.VM.Forge

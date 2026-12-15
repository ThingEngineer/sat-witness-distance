import IntakeClient
namespace SatReview.Gen.Hist.VM.Intake
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
theorem reductions : CoreReductions := Reverse.core uniform
theorem draft : DraftTargets := Reverse.draft uniform
theorem deterministic : DeterministicTarget ordinary3 ∧ DeterministicTarget restricted3 :=
  ⟨draft.left,draft.right.left⟩
theorem randomized : RandomizedTarget ordinary3 ∧ RandomizedTarget restricted3 :=
  draft.right.right
theorem exponential : RPEqNP → Exponential ordinary3 := Reverse.exponential uniform
theorem high (h : RPEqNP) : High ordinary3 :=
  exponentialHigh ordinary3 (exponential h)
theorem original (p : Eventually ordinary3 twoThirds → Randomized ordinary3 twoThirds) :
    Question := Reverse.original uniform p
#print axioms reductions
#print axioms draft
#print axioms deterministic
#print axioms randomized
#print axioms exponential
#print axioms high
#print axioms original
end SatReview.Gen.Hist.VM.Intake

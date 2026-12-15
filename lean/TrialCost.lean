import TrialExact
namespace SatReview.Gen.Hist.VM.Trial
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start
theorem stepPrice : Forge.price roundCode = ⟨717,2⟩ := by
  rw [roundCode,seqC,seqC,arithmetic,seqC,seqC,mulC,mulC,mulC,prepare,seqC,cut,seqC,mulC]
  rfl

#print axioms stepPrice
end SatReview.Gen.Hist.VM.Trial

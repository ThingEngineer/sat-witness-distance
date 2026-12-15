import ForgeBasicFee
namespace SatReview.Gen.Hist.VM.Forge
open Names Iso Aff Selector Schedule Query
theorem wrapPrice : price wrap = ⟨234,1⟩ := by
  rw [wrap,seqC,seqC,seqC,seqC,edgePrice]
  rfl
theorem restPrice : price restCode = ⟨371,2⟩ := by
  rw [restCode,seqC,seqC,seqC,mulC,more,seqC,edgePrice,wrapPrice]
  rfl
theorem groupPrice : price groupCode = ⟨381,2⟩ := by
  have t : hasOne true = (fetch 0 1 ;; fork 0 hasTwo) := rfl
  have v : hasTwo true = restCode := rfl
  rw [groupCode,choiceC,t,seqC,choiceC,v,restPrice]
  rfl
theorem passPrice : price keyPass = ⟨499,2⟩ := by
  rw [keyPass,seqC,seqC,seqC,sweepPrice,orientPrice,groupPrice]
  rfl
theorem bucketPrice : price bucketCode = ⟨506,3⟩ := by
  rw [bucketCode,seqC,seqC,mulC,passPrice]
  rfl
#print axioms wrapPrice
#print axioms restPrice
#print axioms groupPrice
#print axioms passPrice
#print axioms bucketPrice
end SatReview.Gen.Hist.VM.Forge

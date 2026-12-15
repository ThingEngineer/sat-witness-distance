import ForgeDegree
namespace SatReview.Gen.Hist.VM.Forge
open Names Iso Aff Selector Schedule Query
theorem signsPrice : price loadSigns = ⟨18,0⟩ := rfl
theorem litPrice (i : Nat) : price (stepLit i) = ⟨38,1⟩ := rfl
theorem trioPrice : price triplet = ⟨115,1⟩ := by
  rw [triplet,seqC,seqC,seqC,litPrice,litPrice,litPrice]
  rfl
theorem extPrice : price rowsCode = ⟨254,2⟩ := by
  rw [rowsCode,seqC,seqC,mulC,twiceRow,seqC,seqC,trioPrice,signsPrice]
  rfl

theorem inspectPrice : price inspectKey = ⟨64,1⟩ := rfl
theorem sweepPrice : price scanKeys = ⟨91,2⟩ := by
  rw [scanKeys,seqC,seqC,seqC,seqC,seqC,mulC,mulC,inspectPrice]
  rfl
theorem orientPrice : price orient = ⟨20,2⟩ := rfl
theorem edgePrice : price walkEdge = ⟨100,1⟩ := rfl
#print axioms signsPrice
#print axioms litPrice
#print axioms trioPrice
#print axioms extPrice
#print axioms inspectPrice
#print axioms sweepPrice
#print axioms orientPrice
#print axioms edgePrice
end SatReview.Gen.Hist.VM.Forge

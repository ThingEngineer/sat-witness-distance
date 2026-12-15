import StartSize
namespace SatReview.Gen.Hist.VM.Start
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit
theorem priceSum : Forge.price sumCode = ⟨342,1⟩ := rfl
theorem priceTick : Forge.price tick = ⟨370,1⟩ := by
  rw [tick,seqC,priceSum]
  rfl
theorem priceLoop : Forge.price runRank = ⟨760,2⟩ := by
  rw [runRank,seqC,mulC,prime,middle,seqC,seqC tick,priceTick]
  rfl
theorem priceCompare : Forge.price comparison = ⟨1525,2⟩ := by
  rw [comparison,seqC,seqC,priceLoop,pad,seqC,priceTick]
  rfl
theorem priceStart : Forge.price startCode = ⟨1734,2⟩ := by
  rw [startCode,seqC,seqC,priceCompare,allocateCode,seqC,mulC]
  rfl
#print axioms priceSum
#print axioms priceTick
#print axioms priceLoop
#print axioms priceCompare
#print axioms priceStart
end SatReview.Gen.Hist.VM.Start

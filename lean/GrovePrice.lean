import GroveRoot
namespace SatReview.Gen.Hist.VM.Grove
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial
theorem treePrice (s : Bool) : Forge.price (treeCode s) =
    ⟨if s then 713 else 361,3⟩ := by
  rw [treeCode,mulC,half,seqC,seqC,seqC,mulC,mulC,passPair,seqC,seqC,
    merge,choiceC,first,first,seqC,seqC (fetch 5 2),choiceC,choiceC]
  cases s <;> rfl
#print axioms treePrice
end SatReview.Gen.Hist.VM.Grove

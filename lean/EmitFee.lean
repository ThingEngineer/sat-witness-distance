import EmitSpares
namespace SatReview.Gen.Hist.VM.Emit
open Names Iso Aff Selector Schedule Query Forge
def forkPrice (a b : Clock) := plusC (plusC ⟨1,0⟩ (plusC a b)) ⟨1,0⟩
theorem branchPrice (p q : Forge.Block) :
    Forge.price (branch p q) = forkPrice (Forge.price p) (Forge.price q) := rfl
theorem linePrice (w : Line) : Forge.price (lineCode w) =
    plusC (Forge.price (copyLine w)) (plusC (Forge.price (copyLine w))
      (plusC (Forge.price (signCode w.z)) (plusC (Forge.price (signCode w.y))
      (plusC (Forge.price (signCode w.x)) ⟨1,0⟩)))) := rfl
theorem declarePrice (p : Pin) (h : p ≠ .base) :
    Forge.price (lineCode (declareLine p)) = ⟨58,1⟩ := by
  cases p <;> first | rfl | exact False.elim (h rfl)
theorem literalPrice : Forge.price (lineCode literalRow) = ⟨79,1⟩ := rfl
theorem trioPrice (a b z : Bool) : Forge.price (lineCode (truth a b z)) = ⟨79,1⟩ := rfl
theorem truthPrice (a b : Bool) : Forge.price (truthCode a b) = ⟨160,1⟩ := by
  rw [truthCode,choiceC,trioPrice,trioPrice]
  rfl
theorem logicPrice : Forge.price logicCode = ⟨698,1⟩ := by
  rw [logicCode,seqC,seqC,seqC,seqC,truthPrice,truthPrice,truthPrice,truthPrice,
    declarePrice _ (by intro h; cases h)]
  rfl
theorem bridgePrice : Forge.price (render bridgeLines) = ⟨316,1⟩ := by
  rw [bridgeLines,render,seqC,render,seqC,render,seqC,render,seqC,trioPrice,trioPrice,trioPrice,trioPrice]
  rfl
theorem pinPrice : Forge.price (render pins) = ⟨116,1⟩ := by
  rw [pins,render,seqC,render,seqC]
  rfl
#print axioms branchPrice
#print axioms linePrice
#print axioms declarePrice
#print axioms literalPrice
#print axioms trioPrice
#print axioms truthPrice
#print axioms logicPrice
#print axioms bridgePrice
#print axioms pinPrice
end SatReview.Gen.Hist.VM.Emit

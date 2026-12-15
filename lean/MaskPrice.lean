import MaskFit
namespace SatReview.Gen.Hist.VM.Mask
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Grove SatReview.Gen.Hist.VM.Canopy
theorem transformPrice : Forge.price batchCode = ⟨550,4⟩ := by
  rw [batchCode,mulC,go,seqC,columnCode,seqC,seqC,treePrice,transform,seqC,seqC,seqC,
    mulC,item,seqC,seqC,seqC,seqC,seqC,mulC,backward,seqC,mulC]
  rfl

def cap (s : Nat) := K (s+s*s)
def capBudget : Budget cap :=
  ((Budget.fixed 2).mul (together Budget.size Budget.size.sq)).add (Budget.fixed 1)
def chargeBatch := applyBudget (Forge.price batchCode) capBudget
def columnMachine := timedDevice batchCode.code chargeBatch.clock

theorem degree : columnMachine.clock.power = 16 := by
  have t : (tightFee chargeBatch.clock).clock.power = 16 := by
    unfold chargeBatch
    rw [transformPrice]
    rfl
  exact t
#print axioms transformPrice
#print axioms degree
end SatReview.Gen.Hist.VM.Mask

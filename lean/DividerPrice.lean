import DividerInit
namespace SatReview.Gen.Hist.VM.Divider
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial
theorem dividePrice : Forge.price divideCode = ⟨804,3⟩ := by
  rw [divideCode,seqC,rounds,mulC,cycleD,seqC,Trial.stepPrice,refill,seqC,seqC,seqC,seqC,
    fill,seqC,mulC,launch,seqC,mulC]
  rfl

def capacity (s : Nat) := K (s + 8*s*s)
def provision : Budget capacity :=
  ((Budget.fixed 2).mul (together Budget.size
    (((Budget.fixed 8).mul Budget.size).mul Budget.size))).add (Budget.fixed 1)
def dividerFee := applyBudget (Forge.price divideCode) provision
def deviceD := timedDevice divideCode.code dividerFee.clock
theorem registerDegree : dividerFee.clock.power = 6 := by
  unfold dividerFee
  rw [dividePrice]
  rfl
theorem physicalDegree : deviceD.clock.power = 12 := by
  have h : (tightFee dividerFee.clock).clock.power = 12 := by
    unfold dividerFee
    rw [dividePrice]
    rfl
  exact h
#print axioms dividePrice
#print axioms registerDegree
#print axioms physicalDegree
end SatReview.Gen.Hist.VM.Divider

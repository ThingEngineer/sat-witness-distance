import BypassCapacity
namespace SatReview.Gen.Hist.VM.Bypass
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial
theorem priceB : Forge.price block = ⟨1237,2⟩ := by
  rw [block,seqC,seqC,seqC,seqC,seqC,wordCode,wordCode,seqC,seqC,mulC,mulC,mulC,mulC]
  rfl

def ceilingBudget : Budget ceilingB :=
  ((Budget.fixed 2).mul (together Budget.size ((Budget.fixed 13).mul Budget.size))).add
    (Budget.fixed 1)
def allowanceB : Budget capacityB :=
  together ceilingBudget ((((Budget.fixed 2).mul ceilingBudget).add (Budget.fixed 1)).mul Budget.size)
def costB := applyBudget (Forge.price block) allowanceB
def machineB := timedDevice block.code costB.clock

theorem exactB {a : Request} {g : Bits} (h : Framed a g) (r : Bank) (coins : Bits) :
    run machineB (VM.pack (arena (start a g r))) coins =
      (true,VM.pack (arena (output a g r))) :=
  timedDeviceRun (chain (sufficient h r) g r).sound costB.clock
    (Nat.le_trans (block.paid.covers (capacityB (volumeB a g r))) (costB.covers _)) coins
#print axioms priceB
#print axioms exactB
end SatReview.Gen.Hist.VM.Bypass

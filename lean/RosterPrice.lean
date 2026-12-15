import RosterBudget
namespace SatReview.Gen.Hist.VM.Roster
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Grove SatReview.Gen.Hist.VM.Canopy SatReview.Gen.Hist.VM.Mask
theorem selectPrice : Forge.price selectCode = ⟨2253,4⟩ := by
  rw [selectCode,seqC,seqC,transformPrice,addressCode,seqC,seqC,transformPrice,
    frontCode,seqC,seqC,afterLeaves,seqC,seqC,treePrice,leafCode,seqC,buildCount,
    seqC,mulC,Canopy.allocateCode,seqC,seqC,seqC,mulC,mulC,tableCode,seqC,
    rangeCode,seqC,seqC,seqC,seqC,seqC,seqC,mulC,mulC]
  rfl

def cost (L : Nat) : Budget (fun s => limit s (Canopy.period L s)) :=
  let p := periodPolynomial (Budget.size.power 8) L
  let two := Budget.fixed 2
  let a := together (together Budget.size p) p
  let b := together (together a p.sq) p.sq
  let k := (two.mul b).add (Budget.fixed 1)
  let tableCost := (((two.mul p).add two).mul p).add (Budget.fixed 1)
  together (Canopy.allowance L) (together (p.add (Budget.fixed 1))
    (together tableCost (together Budget.size k)))

def priceFor (L : Nat) := applyBudget (Forge.price selectCode) (cost L)
def device (L : Nat) := timedDevice selectCode.code (priceFor L).clock
#print axioms selectPrice
end SatReview.Gen.Hist.VM.Roster

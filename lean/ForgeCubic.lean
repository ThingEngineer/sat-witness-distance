import ForgeFilterFee
namespace SatReview.Gen.Hist.VM.Forge
open Names Iso Aff Selector Schedule Query
theorem renderPrice : price render = ⟨91,1⟩ := rfl
theorem reducePrice : price reduceCode = ⟨1040,3⟩ := by
  rw [reduceCode,seqC,seqC,filterPrice,mulC,renderPrice]
  rfl
theorem schedulePrice : price produce = ⟨1800,3⟩ := by
  rw [produce,seqC,seqC,extPrice,bucketPrice,reducePrice]
  rfl
theorem cubic : registerFee.clock = ⟨115200,3⟩ := by
  have u := schedulePrice
  unfold price at u
  unfold registerFee
  rw [u]
  rfl

def tightFee (c : Clock) : Budget (rawTime c) :=
  let s := together ((Budget.fixed 2).mul Budget.size) (Budget.fixed 2)
  let u := clockBudget c
  let a := together s ((Budget.fixed 4).mul u)
  together ((together (together a (Budget.fixed 2)) a).mul u) (Budget.fixed 1)

theorem degreeSix : (tightFee registerFee.clock).clock.power = 6 := by
  rw [cubic]
  rfl
#print axioms renderPrice
#print axioms reducePrice
#print axioms schedulePrice
#print axioms cubic
#print axioms degreeSix
end SatReview.Gen.Hist.VM.Forge

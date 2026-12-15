import InspectContinue
namespace SatReview.Gen.Hist.VM.Survey
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def measure : Piece := ⟨rebase 4 Schedule.prepare,prepareFee.clock⟩
def compute {f : Bits → Nat} (c : Calc f) : Piece := ⟨rebase 4 c.listing,c.cost.clock⟩
theorem measureOk (h : Head) (r : Bank) :
    Executes measure (Selector.start h r) (cell h 0 [] r) := by
  have b : h.y.length ≤ Flow.mass (Selector.start h r) :=
    Flow.field (List.Mem.tail _ (List.Mem.head _))
  exact runSafe [[],[],[],[]] ((prepareRun h r).grow (monotoneClock _ b))
theorem computeOk {f : Bits → Nat} (c : Calc f) (h : Head) (r : Bank) :
    Executes (compute c) (cell h 0 [] r) (cell h (f h.y) [] r) := by
  have b : h.y.length ≤ Flow.mass (cell h 0 [] r) :=
    Flow.field (List.Mem.tail _ (List.Mem.head _))
  exact runSafe [[],[],[],[]] ((c.run h [] r).grow
    (Nat.le_trans (c.cost.pays h.y) (monotoneClock c.cost.clock b)))
#print axioms measureOk
#print axioms computeOk
end SatReview.Gen.Hist.VM.Survey

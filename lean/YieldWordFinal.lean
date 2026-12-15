import DetLoopExact
namespace SatReview.Gen.Hist.VM.YieldWord
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
open SatReview.Gen.Hist.VM.Steady
variable {α : Exponent} {n : Nat} (P : Fitted.Plan α) (m : Program) (g : CNF n)
def last := startStage (DetLoop.final P m g)
def endpoint := Fitted.stage P g (YieldWord.last P m g)
def padded := classSolve P.s P.L P.b g m
theorem result : extract (endpoint P m g) (Fitted.source P g) = padded P m g := by
  have a := DetLoop.stateEq P m g
  have k : (endpoint P m g).r = (DetLoop.final P m g).r := congrArg Input.r a
  unfold extract
  rw [k]
  rfl
theorem short (w : Width g) : (endpoint P m g).limit < threshold (endpoint P m g) :=
  (stopped (Fitted.legal P g w) rfl (Fitted.pos P g) (Fitted.fast P g w (classAnswer m))).right.left
theorem search (w : Width g) (r : Bank) :
    Executes Harvest.finish
      (Harvest.arranged (Fitted.base P g).n (Fitted.base P g).r (putCNF (Fitted.source P g) [])
        (YieldWord.last P m g) r)
      (Harvest.output (SearchRanks.word (padded P m g)) r) := by
  have h := Fitted.stageLegal P g w (reachedAt P m g (DetLoop.count P g))
  rw [← result]
  exact Harvest.finishOk (endpoint P m g) _ h (short P m g w) r
#print axioms result
#print axioms short
#print axioms search
end SatReview.Gen.Hist.VM.YieldWord

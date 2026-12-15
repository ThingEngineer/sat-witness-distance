import SteadyReset
namespace SatReview.Gen.Hist.VM.Steady
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
variable {α : Exponent} {n : Nat} (P : Fitted.Plan α) (m : Program) (g : CNF n) (v : HistoryState) (r : Bank)
def extra :=
  let j := (Fitted.base P g).r
  putCNF (Fitted.source P g) []::Roster.ticks j::
    Broad.extra P.b (Fitted.height P g)
      (Roster.ticks (Prune.gap P g)::ones j::Roster.ticks (2^j)::r)
def rest := []::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::extra P g r
def bank := []::putCNF g []::historyBits v::rest P g r
def cycle := Flow.join Fill (Flow.join (Retain.cycle P m) Reset)
theorem prepare : Executes Fill (bank P g v r) (Retain.entry P g v (extra P g r)) :=
  FillOk _ _ _ _ _ _ _ _ _ _ _ _ r
theorem restore : Executes Reset (Retain.exit P m g v (extra P g r))
    (bank P g (Retain.next P m g v) r) :=
  ResetOk _ _ _ _ _ _ _ _ _ _ _ _ r
theorem active (w : Width g) (h : Fitted.reached P g (classAnswer m) v)
    (u : Retain.active P g v) :
    Executes (cycle P m) (bank P g v r) (bank P g (Retain.next P m g v) r) :=
  Flow.link (Steady.prepare P g v r)
    (Flow.link (Retain.stepOk P m g v w h u (extra P g r)) (restore P m g v r))
#print axioms prepare
#print axioms restore
#print axioms active
end SatReview.Gen.Hist.VM.Steady

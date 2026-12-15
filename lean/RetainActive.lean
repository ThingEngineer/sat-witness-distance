import RetainPlace
namespace SatReview.Gen.Hist.VM.Retain
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
variable {α : Exponent} {n : Nat} (P : Fitted.Plan α) (m : Program) (g : CNF n) (v : HistoryState)
def reserve (r : Bank) :=
  let j := (Fitted.base P g).r
  Roster.ticks (Prune.gap P g)::ones j::Roster.ticks (2^j)::historyBits v::Roster.ticks j::r
def padding (r : Bank) := []::[]::[]::[]::[]::[]::[]::[]::[]::putCNF g []::[]::[]::[]::[]::[]::r
def entry (r : Bank) := Fitted.input P g v (reserve P g v r)
def exit (r : Bank) := Revise.output (next P m g v) (padding g r)
def cycle := Flow.join (Solo.machine P m) (Flow.join Place stage)
theorem place (r : Bank) :
    Active.RunsOn Place (Solo.result P m g v (reserve P g v r))
      (arena (Revise.entry (Prune.tape P m g v) v (padding g r))) := by
  let d := Fitted.stage P g v
  let j := (Fitted.base P g).r
  exact PlaceOk (Solo.recordOne m d) (Forward.data d) (ownerBits (owners d)) (putCNF g [])
    (Roster.ticks (Prune.gap P g)) (ones j) (Roster.ticks (2^j)) (historyBits v) (Roster.ticks j) r
theorem stepOk (w : Width g) (h : Fitted.reached P g (classAnswer m) v)
    (u : active P g v) (r : Bank) :
    Executes (cycle P m) (Retain.entry P g v r) (exit P m g v r) := by
  have a := Solo.stage P m g w h u (reserve P g v r)
  have b := place P m g v r
  have c : Active.RunsOn stage (arena (Revise.entry (Prune.tape P m g v) v (padding g r)))
      (arena (exit P m g v r)) := transition P m g v w h u (padding g r)
  exact Active.chain a (Active.chain b c)
#print axioms place
#print axioms stepOk
end SatReview.Gen.Hist.VM.Retain

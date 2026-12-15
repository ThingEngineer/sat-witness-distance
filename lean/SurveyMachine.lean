import SurveyLayout
namespace SatReview.Gen.Hist.VM.Survey
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
variable {e : Nat}
def front (q : Chance) (m : Program) := device (getAddr (Schedule.params q m))
def init (g : CNF (e+1)) (v : HistoryState) (r : Bank) :=
  fromBits (putCNF g []) (historyBits v) r
def keep (g : CNF (e+1)) (r : Bank) := Roster.ticks (Schedule.width (putCNF g []))::r
theorem frontOk (g : CNF (e+1)) (q : Chance) (m : Program) (v : HistoryState) (r : Bank) :
    Executes (front q m) (init g v r) (Replay.entry g q v (keep g r)) := by
  have t := ready (getAddr (Schedule.params q m)) (putCNF g []) (historyBits v) r
  rw [addressExact] at t
  exact t
def machine (q : Chance) (m : Program) := Flow.join (front q m) (Inspect.allCode q m)
def result (g : CNF (e+1)) (q : Chance) (v : HistoryState) (r : Bank) :=
  Inspect.finished (Replay.params g q v) g (keep g r)
theorem built (g : CNF (e+1)) (q : Chance) (m : Program) (v : HistoryState)
    (h : Legal (Replay.params g q v) g) (sh : shrinking q (instanceAt q g) v) (r : Bank) :
    Executes (machine q m) (init g v r) (result g q v r) :=
  Flow.link (frontOk g q m v r) (Inspect.generated g q m v h sh (keep g r))
theorem exact (g : CNF (e+1)) (q : Chance) (m : Program) (v : HistoryState)
    (h : Legal (Replay.params g q v) g) (sh : shrinking q (instanceAt q g) v)
    (r : Bank) (coins : Bits) :
    run (Flow.program (machine q m)) (VM.pack (arena (init g v r))) coins =
      (true,VM.pack (arena (result g q v r))) :=
  Flow.execute (built g q m v h sh r) coins
#print axioms frontOk
#print axioms built
#print axioms exact
end SatReview.Gen.Hist.VM.Survey

import ActiveOnes
namespace SatReview.Gen.Hist.VM.Active
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def period (q : Chance) (m : Program) :=
  let p := Schedule.params q m
  (getAddr p).exp (periodFee p)
def calculate {a b l p : Bits → Nat} (x : Calc a) (y : Calc b) (z : Calc l) (k : Calc p) :=
  Flow.join Load (Flow.join (Quotas.writer x y z) (Flow.join (Quotas.compute k) Active.move))
def prepare (q : Chance) (m : Program) :=
  calculate (Quotas.getSample q m) (Quotas.getAmount q m) (getAddr (Schedule.params q m)) (period q m)
def init (s : SurveyVotes.Tape) (y : Bits) (v : HistoryState) (r : Bank) :=
  LoadInput s.records s.gates s.owners y (historyBits v) r
theorem prepareOk {e : Nat} (g : CNF (e+1)) (q : Chance) (m : Program) (v : HistoryState)
    (w : Bits) (r : Bank) :
    let s := SurveyVotes.source (Replay.params g q v) w (sampleSize q (stageCap q (instanceAt q g)))
    Executes (Active.prepare q m) (Active.init s (putCNF g []) v r)
      (Revise.entry s v (saved (putCNF g []) r)) := by
  let y := putCNF g []
  let h := Quotas.head g v [] []
  let d := Replay.params g q v
  let k := sampleSize q (stageCap q (instanceAt q g))
  let s := SurveyVotes.source d w k
  let u := s.gates::s.owners::w::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r
  have a := LoadOk w s.gates s.owners y (historyBits v) r
  have b := Quotas.generated g q m v [] [] u
  have c := Quotas.computeOk (period q m) h (s.count::s.margin::Roster.ticks s.width::u)
  have j : 2^addr (Schedule.params q m) h.y = 2^s.width := congrArg (fun i => 2^i) (Query.addressExact g q m)
  rw [j] at c
  exact Flow.link a (Flow.link b (Flow.link c (moveOk s (tally (Schedule.span y))
    (tally (Schedule.width y)) (tally (counts y).fst) y v r)))
#print axioms prepareOk
end SatReview.Gen.Hist.VM.Active

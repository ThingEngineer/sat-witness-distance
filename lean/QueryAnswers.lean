import QueryStage
namespace SatReview.Gen.Hist.VM.Query
open Names Iso Aff Selector Schedule
def answer (q : Chance) (m : Program) (base : Input) (v : HistoryState) (b : Bits) (r : Bank) :=
  let A := stageCap q base
  let d := atStage base v
  if stageBits q A m d ≤ b.length then output [] (voteRecords q A m d b) r
  else output [true] [] r

theorem reportExact (q : Chance) (m : Program) (base : Input) (v : HistoryState) (b : Bits) (r : Bank) :
    report (config q m) m.code (restrictedPacket (atStage base v)) b base.n r =
      answer q m base v b r := by
  unfold report replies
  rw [needed,sampleEval,fuelEval]
  rfl

def stageCode (q : Chance) (m : Program) := stage (config q m) m.code

theorem stageExact (q : Chance) (m : Program) (base : Input) (v : HistoryState)
    (h : Head) (t : Nat) (s b : Bits) (r : Bank) (e : (counts h.y).fst = base.n) :
    let d := atStage base v
    Runs (stageCode q m) (initial h t s (generate d) b r)
      (stageTime (config q m) (restrictedPacket d).length base.n b.length)
      (dock h t s (answer q m base v b r)) := by
  let d := atStage base v
  have z := stageRun (config q m) m.code h t s (classQuery d) (classTriples d) b r
  dsimp only at z
  rw [e] at z
  dsimp only
  rw [generated,← reportExact]
  exact z

theorem underflow (q : Chance) (m : Program) (base : Input) (v : HistoryState) (b : Bits)
    (h : b.length < stageBits q (stageCap q base) m (atStage base v)) (r : Bank) :
    answer q m base v b r = output [true] [] r := if_neg (Nat.not_le_of_gt h)
#print axioms reportExact
#print axioms stageExact
#print axioms underflow
end SatReview.Gen.Hist.VM.Query

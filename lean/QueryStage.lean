import QueryCopy
namespace SatReview.Gen.Hist.VM.Query
open Names Iso Aff Selector Schedule
def load := connect receive (rebase 10 copyN)
def stage (p : Params) (ops : Code) := connect load (rebase 11 (pipeline p ops))
def stageTime (p : Params) (s n t : Nat) := moveTime t + copyTime n + runTime p s n t

def initial (h : Head) (t : Nat) (s : Bits) (a : RowsIn) (b : Bits) (r : Bank) :=
  slot h (tally t) b s (inputs h.y (waiting a [] r))

theorem loadRun (h : Head) (t : Nat) (s : Bits) (a : RowsIn) (b : Bits) (r : Bank) :
    let n := (counts h.y).fst
    Runs load (initial h t s a b r) (moveTime b.length + copyTime n)
      (dock h t s (start a b n r)) := by
  let w := [h.x,h.y,h.tape,h.level,tally t,[],[],s,tally (Schedule.span h.y),tally (Schedule.width h.y)]
  exact (receiveRun h t s a b r).thenRun (runSafe w (Query.copyRun a b (counts h.y).fst r))

theorem stageRun (p : Params) (ops : Code) (h : Head) (t : Nat) (s : Bits)
    {a : Nat} (g : CNF a) (l : trueTriples g) (b : Bits) (r : Bank) :
    let x := putCNF g []
    let n := (counts h.y).fst
    Runs (stage p ops) (initial h t s (rowsOf g) b r) (stageTime p x.length n b.length)
      (dock h t s (report p ops x b n r)) := by
  exact (loadRun h t s (rowsOf g) b r).thenRun
    (runSafe (dock h t s []) (pipelineRun g l p ops b (counts h.y).fst r))
#print axioms loadRun
#print axioms stageRun
end SatReview.Gen.Hist.VM.Query

import QueryCounters
namespace SatReview.Gen.Hist.VM.Query
open Names Iso Aff Selector Schedule
def prepare (p : Params) := connect (setCounters p) (empty 8)
def readyTime (p : Params) (s n : Nat) := counterTime p s n + (s+1)
def ready (x b : Bits) (n u k : Nat) (r : Bank) :=
  (batchState 0 x b u k [] (tally n::r)).data

theorem readyRun (p : Params) (x b : Bits) (n : Nat) (r : Bank) :
    Runs (prepare p) (measured x b n r) (readyTime p x.length n)
      (ready x b n (evalAt x.length n (fuelExpr p)) (evalAt x.length n (countExpr p)) r) := by
  let k := evalAt x.length n (countExpr p)
  let u := evalAt x.length n (fuelExpr p)
  have t := emptyRun [[],[],[],b,tally u,tally k,[],rev x []] (tally x.length) (tally n::r)
  rw [tallyLen] at t
  exact (setRun p x b n r).thenRun t

def start (a : RowsIn) (b : Bits) (n : Nat) (r : Bank) :=
  inlet a b ([]::tally n::r)
def prepareRows (p : Params) := connect encodeRows (prepare p)
def prepTime (p : Params) (s n : Nat) := encodeTime s + readyTime p s n

theorem prepared (q : Chance) (m : Program) (base : Input) (v : HistoryState)
    (b : Bits) (r : Bank) :
    let d := atStage base v
    let x := restrictedPacket d
    let A := stageCap q base
    Runs (prepareRows (config q m)) (start (generate d) b base.n r)
      (prepTime (config q m) x.length base.n)
      (batchState 0 x b (queryTape m d) (sampleSize q A) [] (tally base.n::r)).data := by
  let d := atStage base v
  have a := (encodeRun (classQuery d) (classTriples d) b (tally base.n::r)).thenRun
    (readyRun (config q m) (restrictedPacket d) b base.n r)
  rw [sampleEval,fuelEval] at a
  dsimp only
  rw [generated]
  exact a
#print axioms readyRun
#print axioms prepared
end SatReview.Gen.Hist.VM.Query

import QueryCompactSize
namespace SatReview.Gen.Hist.VM.Query
open Names Iso Aff Selector Schedule
def compactCode (q : Chance) (m : Program) :=
  connect (rebase 11 unpackRows) (stageCode q m)
def compactTime (p : Params) (s n t : Nat) := expansionTime s + stageTime p s n t
def compact (d : Input) := compactRows (classQuery d)

theorem compactRun (q : Chance) (m : Program) (base : Input) (v : HistoryState)
    (h : Head) (t : Nat) (s b : Bits) (r : Bank) (e : (counts h.y).fst = base.n) :
    let d := atStage base v
    Runs (compactCode q m) (initial h t s (compact d) b r)
      (compactTime (config q m) (restrictedPacket d).length base.n b.length)
      (dock h t s (answer q m base v b r)) := by
  let d := atStage base v
  let w := [h.x,h.y,h.tape,h.level,tally t,b,[],s,tally (Schedule.span h.y),
    tally (Schedule.width h.y),tally (counts h.y).fst]
  have k := runSafe w (unpackRun (classQuery d) (classTriples d) [] ([]::[]::r))
  have u := stageExact q m base v h t s b r e
  dsimp only at u
  rw [generated] at u
  exact k.thenRun u

theorem compactEntry (q : Chance) (m : Program) (base : Input) (v : HistoryState)
    (b : Bits) (r : Bank) :
    let d := atStage base v
    let x := restrictedPacket d
    let A := stageCap q base
    Runs (connect unpackRows (prepareRows (config q m))) (start (compact d) b base.n r)
      (expansionTime x.length + prepTime (config q m) x.length base.n)
      (batchState 0 x b (queryTape m d) (sampleSize q A) [] (tally base.n::r)).data := by
  let d := atStage base v
  have u := prepared q m base v b r
  dsimp only at u
  rw [generated] at u
  exact (unpackRun (classQuery d) (classTriples d) b ([]::tally base.n::r)).thenRun u
#print axioms compactRun
#print axioms compactEntry
end SatReview.Gen.Hist.VM.Query

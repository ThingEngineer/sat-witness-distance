import RetainMachine
namespace SatReview.Gen.Hist.VM.Retain
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def joined := Flow.join Sift.Save (Flow.join Prune.allRanks (Flow.join Sift.Front Retain.machine))
theorem combine {s : SurveyVotes.Tape} {f : Nat → Bool}
    (h : Prune.Correct s f) (p : 0 < (gather f 0 (2^s.width)).length) (t : Bits) (r : Bank) :
    Executes joined (Sift.entry s t r) (Sift.result (gather f 0 (2^s.width)) t (Sift.pad r)) := by
  let k := Roster.ticks (2^s.width)
  let v := serialize (2^s.width) f
  have u := Sift.SaveOk (ones s.width) s.margin s.records s.count s.gates s.owners k t r
  have g := Sift.FrontOk (SurveyVotes.index s.width 0) s.margin s.records s.count s.gates s.owners v k t r
  exact Flow.link u (Flow.link (Prune.generate h (k::t::r))
    (Flow.link g (Retain.execute f _ p t (Sift.pad r))))
def stage := Flow.join Revise.unpack (Flow.join joined Revise.machine)
theorem runStage {s : SurveyVotes.Tape} {f : Nat → Bool}
    (h : Prune.Correct s f) (p : 0 < (gather f 0 (2^s.width)).length)
    (v : HistoryState) (r : Bank) (l : 2^s.width ≤ v.snd) :
    Executes stage (Revise.entry s v r)
      (Revise.output (Revise.after v s.width (gather f 0 (2^s.width))) r) :=
  Flow.link (Revise.readHistory s v r) (Flow.link (combine h p (Revise.maps v) (Revise.meta v s.width r))
    (Revise.updateOk v s.width _ r l))
#print axioms combine
#print axioms runStage
end SatReview.Gen.Hist.VM.Retain

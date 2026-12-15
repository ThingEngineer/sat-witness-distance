import PruneRank
namespace SatReview.Gen.Hist.VM.Prune
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
open SatReview.Gen.Hist.VM.SurveyVotes
def step := Flow.join SurveyVotes.Load (Flow.join Prune.machine SurveyVotes.finish)
def Correct (s : SurveyVotes.Tape) (f : Nat → Bool) :=
  ∀ i z r, Executes Prune.step (row s (Direct.word s.width i) z r)
    (row s (Character.dec (Direct.word s.width i)) (f i::z) r)
def source (d : Input) (x : Bits) (n : Nat) : SurveyVotes.Tape :=
  ⟨d.r,Roster.ticks n,packetWord x [],Roster.ticks 0,Forward.data d,ownerBits (owners d)⟩
theorem correct (d : Input) (o : LayoutOK d) (x : Bits) (n : Nat)
    (h : ∀ i, Ledger.Valid (Circuit.evaluated d i).fst (scoreEnv d i) (cutoff d) (record d).next) :
    Prune.Correct (Prune.source d x n) (fun i => selected d i x n) := by
  intro i z r
  let y := Direct.word d.r i
  let g := Forward.data d
  let u := ownerBits (owners d)
  let w := packetWord x []
  let m := Roster.ticks n
  let k := Roster.ticks 0
  let es := (Circuit.evaluated d i).fst
  exact Flow.link (SurveyVotes.LoadOk y m w k g u z r)
    (Flow.link (rank d o i x n (y::g::u::z::r) (h i))
      (SurveyVotes.finishOk _ (Ballot.predictions d i) m w k (Ledger.tape es)
        [Ledger.base d i] y g u z r))
#print axioms correct
end SatReview.Gen.Hist.VM.Prune

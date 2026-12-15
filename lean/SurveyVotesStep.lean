import SurveyVotesCollect
namespace SatReview.Gen.Hist.VM.SurveyVotes
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
structure Tape where
  width : Nat
  margin : Bits
  records : Bits
  count : Bits
  gates : Bits
  owners : Bits
def row (s : Tape) (y z : Bits) (r : Bank) :=
  LoadInput y s.margin s.records s.count s.gates s.owners z r
def step (a b : Nat) := Flow.join Load (Flow.join (Knowledge.machine a b) SurveyVotes.finish)
def Correct (s : Tape) (a b : Nat) (f : Nat → Bool) :=
  ∀ i z r, Executes (step a b) (row s (Direct.word s.width i) z r)
    (row s (Character.dec (Direct.word s.width i)) (f i::z) r)
def source (d : Input) (w : Bits) (k : Nat) : Tape :=
  ⟨d.r,Poll.margin d,w,Roster.ticks k,Forward.data d,ownerBits (owners d)⟩
theorem correct (q : Chance) (A : Nat) (m : Program) (d : Input) (bits : Bits)
    (e : stageBits q A m d ≤ bits.length) (o : LayoutOK d) (b : Gen.Block) (k : Nat)
    (ax : d.axes = Panels.pairs b k) (h : b.rows.length = 2^b.width)
    (l : d.r = (b.width+b.width)*k+1) :
    Correct (source d (voteRecords q A m d bits) (sampleSize q A))
      (markMean q+1) (markScale q) (Hist.vote q A m d bits) := by
  intro i z r
  let y := Direct.word d.r i
  let g := Forward.data d
  let u := ownerBits (owners d)
  let w := voteRecords q A m d bits
  let n := Roster.ticks (sampleSize q A)
  let es := (Circuit.evaluated d i).fst
  exact Flow.link (LoadOk y (Poll.margin d) w n g u z r)
    (Flow.link (Knowledge.evaluate q A m d bits e i (y::g::u::z::r) o b k ax h l)
      (finishOk _ (Ballot.predictions d i) (Poll.margin d) w n (Ledger.tape es)
        [Ledger.base d i] y g u z r))
#print axioms correct
end SatReview.Gen.Hist.VM.SurveyVotes

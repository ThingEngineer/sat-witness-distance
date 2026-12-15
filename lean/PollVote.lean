import PollCopy
namespace SatReview.Gen.Hist.VM.Poll
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
variable {k n s u : Nat} {r : Bank} {w : Bits}
def retain (a b : Nat) := Flow.join Copy (machine a b)
def beginAt (d : Input) (i k : Nat) (w : Bits) (r : Bank) :=
  CopyInput (Poll.pred d i) (margin d) w (Roster.ticks k) r
def endAt (d : Input) (i k : Nat) (w : Bits) (v : Bool) (r : Bank) :=
  result (Poll.pred d i) (margin d) v (w::Roster.ticks k::r)
theorem keep (d : Input) (i a b : Nat) (r : Bank) (f : Framed k w) :
    Executes (retain a b) (Poll.beginAt d i k w r)
      (endAt d i k w (decide (a*k ≤ b*hits d i k w)) r) :=
  Flow.link (CopyOk _ _ _ _ _) (evaluate d i a b (w::Roster.ticks k::r) f)
def device (q : Chance) := retain (markMean q+1) (markScale q)
theorem recordedVote (q : Chance) (A : Nat) (m : Program) (d : Input) (b : Bits)
    (i : Nat) (r : Bank) :
    let w := voteRecords q A m d b
    let k := sampleSize q A
    Executes (device q) (Poll.beginAt d i k w r)
      (endAt d i k w (voteFrom q A d i w) r) :=
  keep d i (markMean q+1) (markScale q) r
    (frames m.code (restrictedPacket d) (queryTape m d) (sampleSize q A) 0 b [] .nil)
theorem exactVote (q : Chance) (A : Nat) (m : Program) (d : Input) (b : Bits)
    (e : stageBits q A m d ≤ b.length) (i : Nat) (r : Bank) (coins : Bits) :
    let w := voteRecords q A m d b
    let k := sampleSize q A
    run (Flow.program (device q)) (VM.pack (arena (Poll.beginAt d i k w r))) coins =
      (true,VM.pack (arena (endAt d i k w (Hist.vote q A m d b i) r))) := by
  have t := recordedVote q A m d b i r
  dsimp only at t
  rw [voteSaved q A m d b e i] at t
  exact Flow.execute t coins
#print axioms keep
#print axioms recordedVote
#print axioms exactVote
end SatReview.Gen.Hist.VM.Poll

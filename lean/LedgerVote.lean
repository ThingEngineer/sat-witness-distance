import LedgerArrange
namespace SatReview.Gen.Hist.VM.Ledger
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def voteCode (a b : Nat) := Flow.join writer (Flow.join Arrange (Poll.retain a b))
def launch (d : Input) (es : Entries) (v : Bool) (w : Bits) (k : Nat) (r : Bank) :=
  Ledger.init (owners d) es v (Poll.margin d::w::Roster.ticks k::r)
def result (d : Input) (i : Nat) (es : Entries) (w : Bits) (k : Nat) (v : Bool) (r : Bank) :=
  Poll.endAt d i k w v (Ledger.tape es::[Ledger.base d i]::r)
theorem runVote (q : Chance) (A : Nat) (m : Program) (d : Input) (b : Bits)
    (e : stageBits q A m d ≤ b.length) (i : Nat) (es : Entries) (r : Bank)
    (p : Valid es (scoreEnv d i) (cutoff d) (record d).next) :
    let w := voteRecords q A m d b
    let k := sampleSize q A
    Executes (voteCode (markMean q+1) (markScale q)) (Ledger.launch d es (Ledger.base d i) w k r)
      (Ledger.result d i es w k (Hist.vote q A m d b i) r) := by
  let w := voteRecords q A m d b
  let k := sampleSize q A
  let v := Ledger.base d i
  let t := Ledger.tape es
  have h := Poll.recordedVote q A m d b i (t::[v]::r)
  dsimp only at h
  rw [voteSaved q A m d b e i] at h
  exact Flow.link (generate d i es (Poll.margin d::w::Roster.ticks k::r) p)
    (Flow.link (ArrangeOk t (Ballot.predictions d i) [v] (Poll.margin d) w (Roster.ticks k) r) h)
#print axioms runVote
end SatReview.Gen.Hist.VM.Ledger

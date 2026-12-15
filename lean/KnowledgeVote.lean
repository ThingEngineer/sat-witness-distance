import KnowledgeTransfer
namespace SatReview.Gen.Hist.VM.Knowledge
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def prepare := Flow.join Circuit.program Transfer
def input (d : Input) (i : Nat) (w : Bits) (k : Nat) (r : Bank) :=
  Circuit.init (Forward.data d) (Direct.word d.r i)
    (ownerBits (owners d)::Poll.margin d::w::Roster.ticks k::r)
def pad (r : Bank) : Bank := []::[]::[]::r
theorem prepareOk (d : Input) (o : LayoutOK d) (i : Nat) (w : Bits) (k : Nat) (r : Bank) :
    Executes Knowledge.prepare (Knowledge.input d i w k r)
      (Ledger.launch d (Circuit.evaluated d i).fst (Ledger.base d i) w k (pad r)) := by
  let es := (Circuit.evaluated d i).fst
  let b := (Circuit.evaluated d i).snd
  let t := ownerBits (owners d)::Poll.margin d::w::Roster.ticks k::r
  have u := Circuit.runRank (Forward.gates d) (d.r-1) i t
  have e : d.r-1+1 = d.r := (Nat.add_comm _ _).trans (widthSplit o.pos)
  rw [e] at u
  have f : Ledger.base d i = !(digit i 0) := congrArg (fun x : Bool => !x) (Knowledge.root d o i)
  rw [f]
  exact Flow.link u (TransferOk (Ledger.tape es) b [!(digit i 0)] (ownerBits (owners d))
    (Poll.margin d) w (Roster.ticks k) r)
def machine (a b : Nat) := Flow.join Knowledge.prepare (Ledger.voteCode a b)
def output (d : Input) (i : Nat) (w : Bits) (k : Nat) (v : Bool) (r : Bank) :=
  Ledger.result d i (Circuit.evaluated d i).fst w k v (pad r)
theorem evaluate (q : Chance) (A : Nat) (m : Program) (d : Input) (bits : Bits)
    (e : stageBits q A m d ≤ bits.length) (i : Nat) (r : Bank)
    (o : LayoutOK d) (b : Gen.Block) (k : Nat)
    (ax : d.axes = Panels.pairs b k) (h : b.rows.length = 2^b.width)
    (l : d.r = (b.width+b.width)*k+1) :
    let w := voteRecords q A m d bits
    let n := sampleSize q A
    Executes (machine (markMean q+1) (markScale q)) (Knowledge.input d i w n r)
      (Knowledge.output d i w n (Hist.vote q A m d bits i) r) :=
  Flow.link (prepareOk d o i _ _ r)
    (Ledger.runVote q A m d bits e i _ (pad r) (coverage d o i b k ax h l))
#print axioms prepareOk
#print axioms evaluate
end SatReview.Gen.Hist.VM.Knowledge

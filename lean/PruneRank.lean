import PruneFlip
namespace SatReview.Gen.Hist.VM.Prune
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def input (d : Input) (i : Nat) (x : Bits) (n : Nat) (r : Bank) :=
  Circuit.init (Forward.data d) (Direct.word d.r i)
    (ownerBits (owners d)::Roster.ticks n::packetWord x []::Roster.ticks 0::r)
def output (d : Input) (i : Nat) (x : Bits) (n : Nat) (r : Bank) :=
  Poll.result (Ballot.predictions d i) (Roster.ticks n) (selected d i x n)
    (packetWord x []::Roster.ticks 0::Ledger.tape (Circuit.evaluated d i).fst::
      [Ledger.base d i]::Knowledge.pad r)
def machine := Flow.join Knowledge.prepare (Flow.join Ledger.writer (Flow.join Ledger.Arrange compareOne))
theorem rank (d : Input) (o : LayoutOK d) (i : Nat) (x : Bits) (n : Nat) (r : Bank)
    (h : Ledger.Valid (Circuit.evaluated d i).fst (scoreEnv d i) (cutoff d) (record d).next) :
    Executes machine (Prune.input d i x n r) (Prune.output d i x n r) := by
  let es := (Circuit.evaluated d i).fst
  let b := (Circuit.evaluated d i).snd
  let w := packetWord x []
  let m := Roster.ticks n
  let k := Roster.ticks 0
  let t := ownerBits (owners d)::m::w::k::r
  have u := Circuit.runRank (Forward.gates d) (d.r-1) i t
  have e : d.r-1+1 = d.r := (Nat.add_comm _ _).trans (widthSplit o.pos)
  rw [e] at u
  have f : Ledger.base d i = !(digit i 0) := congrArg (fun x : Bool => !x) (Knowledge.root d o i)
  have z := Knowledge.TransferOk (Ledger.tape es) b [Ledger.base d i] (ownerBits (owners d)) m w k r
  rw [← f] at u
  exact Flow.link (Flow.link u z) (Flow.link
    (Ledger.generate d i es (m::w::k::Knowledge.pad r) h)
    (Flow.link (Ledger.ArrangeOk (Ledger.tape es) (Ballot.predictions d i) [Ledger.base d i] m w k (Knowledge.pad r))
      (compareOk d i x n (Ledger.tape es::[Ledger.base d i]::Knowledge.pad r))))
#print axioms rank
end SatReview.Gen.Hist.VM.Prune

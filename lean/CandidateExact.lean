import CandidateSave
namespace SatReview.Gen.Hist.VM.Candidate
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def finish := Flow.join Prepare (Flow.join Candidate.pad (Flow.join Save Candidate.verify))
def machine := Flow.join RestoreRank.machine Candidate.finish
def input {n : Nat} (g : CNF n) (w i : Nat) (ms : List MapData) (r : Bank) :=
  RestoreRank.input w n i ms [] (putCNF g []::r)
def output {n : Nat} (g : CNF n) (w x : Nat) (r : Bank) :=
  []::[]::[]::[]::[]::[eval (asBit x) g]::packetWord (Direct.word n x) []::
    []::[]::[]::[]::[]::[]::[]::Roster.ticks (2^w)::Roster.ticks n::putCNF g []::r
variable {n w i k : Nat} {ms : List MapData} (g : CNF n)
theorem finishOk (h : Width g) (u : i < 2^n) (w : Nat) (r : Bank) :
    Executes Candidate.finish (RestoreRank.output w n i [] (putCNF g []::r))
      (Candidate.output g w i r) := by
  let y := putCNF g []
  let p := Roster.ticks (2^w)
  let c := Roster.ticks n
  let t := Direct.word n i
  have a := PrepareOk (Forge.binary i) p c y r
  have b := padded u ([]::[]::[]::y::[]::[]::[]::[]::[]::[]::p::c::y::r)
  have f := SaveOk t y p c r
  rw [Candidate.output,← Direct.evaluates g h i]
  exact Flow.link a (Flow.link b (Flow.link f (verifierOk t y _)))
theorem checkRank (h : Width g) (c : Chain w ms k (2^n)) (l : i < k) (r : Bank) :
    Executes machine (Candidate.input g w i ms r) (Candidate.output g w (rebuild w ms i) r) :=
  Flow.link (RestoreRank.rebuildOk c l [] _) (finishOk g h (liftBound c l) w r)
theorem exactRank (h : Width g) (c : Chain w ms k (2^n)) (l : i < k) (r : Bank) (coins : Bits) :
    run (Flow.program machine) (VM.pack (arena (Candidate.input g w i ms r))) coins =
      (true,VM.pack (arena (Candidate.output g w (rebuild w ms i) r))) :=
  Flow.execute (checkRank g h c l r) coins
#print axioms finishOk
#print axioms checkRank
#print axioms exactRank
end SatReview.Gen.Hist.VM.Candidate

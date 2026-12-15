import CircuitDevice
namespace SatReview.Gen.Hist.VM.Circuit
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def program := Flow.join Circuit.begin machine
def tail (n i : Nat) := serialize n (fun j => digit i (j+1))
def outcome (gs : Gates) (n i : Nat) := evaluate gs (seed (digit i 0)) (Circuit.tail n i)
theorem runRank (gs : Gates) (n i : Nat) (r : Bank) :
    Executes Circuit.program (Circuit.init (Forward.forward gs [false]) (Direct.word (n+1) i) r)
      (endState (outcome gs n i) ([!(digit i 0)]::r)) :=
  Flow.link (initOk _ _ _ _) (Circuit.execute _ _ _ _)
def evaluated (d : Input) (i : Nat) := outcome (Forward.gates d) (d.r-1) i
theorem rankExact (d : Input) (i : Nat) (p : 0 < d.r) (r : Bank) (coins : Bits) :
    run (Flow.program Circuit.program)
      (VM.pack (arena (Circuit.init (Forward.data d) (Direct.word d.r i) r))) coins =
        (true,VM.pack (arena (endState (evaluated d i) ([!(digit i 0)]::r)))) := by
  have t := runRank (Forward.gates d) (d.r-1) i r
  have e : d.r-1+1 = d.r := (Nat.add_comm _ _).trans (widthSplit p)
  rw [e] at t
  exact Flow.execute t coins
#print axioms runRank
#print axioms rankExact
end SatReview.Gen.Hist.VM.Circuit

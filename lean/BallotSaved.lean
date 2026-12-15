import BallotMachine
namespace SatReview.Gen.Hist.VM.Ballot
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def predictions (d : Input) (i : Nat) := pattern (scoreEnv d i) (cutoff d) (owners d)
def margin (d : Input) := deviation d.maps.length d.r
def input (d : Input) (i : Nat) (u : Bits) (r : Bank) :=
  cells (predictions d i) u (margin d) 0 r
theorem exactLoss (d : Input) (i : Nat) (u : Bits) :
    total (scoreEnv d i) (cutoff d) (owners d) u 0 =
      cachedLoss d (fun a => readBit u a.val) i := by
  rw [cacheEq,compute]
  apply agrees
  intro j h
  rw [Nat.zero_add,extend,dif_pos h]
theorem thresholdEq (d : Input) :
    edge (owners d) (margin d) = (owners d).length + errorCap d := by
  rw [edge,errorCap,margin,Nat.add_comm (deviation _ _) _,Nat.add_assoc,Nat.add_comm (deviation _ _) _]
theorem evaluate (d : Input) (i : Nat) (u : Bits) (r : Bank) :
    Executes machine (input d i u r) (result (fromSaved d i u) r) := by
  have p := runScore (scoreEnv d i) (cutoff d) (owners d) u (margin d) r
  rw [exactLoss,thresholdEq] at p
  exact p
theorem exactMark (d : Input) (i : Nat) (u : Bits) (r : Bank) (coins : Bits) :
    run (Flow.program machine) (VM.pack (arena (input d i u r))) coins =
      (true,VM.pack (arena (result (fromSaved d i u) r))) :=
  Flow.execute (evaluate d i u r) coins
#print axioms exactLoss
#print axioms thresholdEq
#print axioms evaluate
#print axioms exactMark
end SatReview.Gen.Hist.VM.Ballot

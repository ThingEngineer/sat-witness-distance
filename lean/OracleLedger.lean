import OracleTraffic
namespace SatReview.Gen.Hist.VM
open Names
variable {n s L : Nat} {b : Block} {α : Exponent}

theorem ordinaryLedger (F : DeterministicFamily α s L b) (g : CNF n) (m : Program) :
    travel m packet (transcript s L b g m).fst ≤
      (traceBudget m (trafficClock s L m)).clock.bound (putCNF g []).length := by
  apply boundTrace m packet (oracleCharge m)
    (fun u => Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  rw [(fees m _).left]
  exact trafficBound F g m

theorem restrictedLedger (F : DeterministicFamily α s L b) (g : CNF n) (m : Program) :
    travel m restrictedPacket (restrictedTranscript s L b g m).fst ≤
      (traceBudget m (trafficClock s L m)).clock.bound (putCNF g []).length := by
  apply boundTrace m restrictedPacket (restrictedOracleCharge m)
    (fun u => Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  rw [(fees m _).right]
  exact restrictedTrafficBound F g m

theorem machineTraffic (α : Exponent) :
    ∃ s L b, DeterministicFamily α s L b ∧ ∀ m, ∃ c : Clock, ∀ n (g : CNF n),
      travel m packet (transcript s L b g m).fst ≤ c.bound (putCNF g []).length ∧
      travel m restrictedPacket (restrictedTranscript s L b g m).fst ≤ c.bound (putCNF g []).length := by
  cases deterministicFamily α with
  | intro s h =>
    cases h with
    | intro L u =>
      cases u with
      | intro b z =>
        exact ⟨s,L,b,z,fun m => ⟨_,fun _ g => ⟨ordinaryLedger z g m,restrictedLedger z g m⟩⟩⟩
#print axioms ordinaryLedger
#print axioms restrictedLedger
#print axioms machineTraffic
end SatReview.Gen.Hist.VM

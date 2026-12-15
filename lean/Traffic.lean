import Bill
namespace SatReview.Gen.Hist
open Names
variable {n s L : Nat} {b : Block} {α : Exponent}

def trafficClock (s L : Nat) (m : Program) : Clock :=
  ⟨2*feeFactor m * (2^s*2^s)^trafficDegree m L, trafficDegree m L⟩

def transcript (s L : Nat) (b : Block) (g : CNF n) (m : Program) :=
  callRecord (scaleFor s g) L (initialWide s b g) m

theorem recordedSolve (g : CNF n) (m : Program) :
    extract (transcript s L b g m).snd (expanded g (parameters s b g)) =
      paddedSolve s L b g m := by
  unfold transcript callRecord
  rw [traceFinal]
  rfl

theorem trafficBound (F : DeterministicFamily α s L b) (g : CNF n) (m : Program) :
    charge m (transcript s L b g m).fst ≤ (trafficClock s L m).bound (putCNF g []).length := by
  have t := totalBill (base := initialWide s b g) m (powerPositive (powPos s) (heightFor s g)) rfl (F.calls n g)
    (F.variables n g)
  have l := Nat.le_trans (F.linearScale n g)
    (Nat.mul_le_mul_left _ (Nat.le_trans (inputMinimum g) (Nat.le_succ _)))
  have r := Nat.pow_le_pow_of_le_left l (trafficDegree m L)
  rw [powerTimes] at r
  have a := Nat.mul_le_mul_left (2*feeFactor m) r
  rw [← Rank.reassoc] at a
  exact Nat.le_trans t a

theorem clockedTraffic (α : Exponent) : ∃ s L b, DeterministicFamily α s L b ∧
    ∀ m, ∃ c : Clock, ∀ n (g : CNF n),
      charge m (transcript s L b g m).fst ≤ c.bound (putCNF g []).length := by
  cases deterministicFamily α with
  | intro s h =>
    cases h with
    | intro L t =>
      cases t with
      | intro b f =>
        exact ⟨s,L,b,f,fun m => ⟨trafficClock s L m,fun _ g => trafficBound f g m⟩⟩
#print axioms recordedSolve
#print axioms trafficBound
#print axioms clockedTraffic
end SatReview.Gen.Hist

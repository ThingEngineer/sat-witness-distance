import DetLoopSpace
namespace SatReview.Gen.Hist.VM.DetLoop
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
open SatReview.Gen.Hist.VM.Steady
variable {α : Exponent} {n : Nat} (P : Fitted.Plan α) (m : Program) (g : CNF n)
def code := each 51 (Steady.unit (Steady.machine P m))
def current (i k : Nat) (r : Bank) :=
  Steady.bank P g (snapshot P m g i) (Roster.ticks k::r)
theorem walk (r : Bank) (w : Width g) (i k : Nat) (a : i+k = count P g) :
    Forge.Walk (room (size P g r)) 51 (Steady.unit (Steady.machine P m)) i
      (DetLoop.input P g r) (current P m g i k r) := by
  induction i generalizing k with
  | zero =>
    rw [Nat.zero_add] at a
    rw [a]
    exact Forge.Walk.nil _ _ _ _
  | succ i ih =>
    rw [Nat.succ_add] at a
    have l : k ≤ count P g :=
      Nat.le_trans (Nat.le_succ _) (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq a))
    have h := Steady.move P m g (Roster.ticks k::r) w i
    have t : Good (room (size P g r)) (Steady.unit (Steady.machine P m))
        (current P m g i k r) (current P m g (i+1) k r) :=
      ⟨Runs.grow h (monotoneClock (Steady.machine P m).clock (bound P m g r w i k l))⟩
    have v := once (Steady.bank P g (snapshot P m g i) []) (Roster.ticks k) r t
    exact (ih (k+1) a).append v
#print axioms walk
end SatReview.Gen.Hist.VM.DetLoop

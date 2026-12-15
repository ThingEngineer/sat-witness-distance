import SteadyStep
namespace SatReview.Gen.Hist.VM.Steady
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
variable {α : Exponent} {n : Nat} (P : Fitted.Plan α) (m : Program) (g : CNF n) (v : HistoryState) (r : Bank)
def state (i : Nat) := drive (Fitted.policy P g) (classAnswer m) i (Fitted.base P g)
def snapshot (i : Nat) := startStage (state P m g i)
theorem same (i : Nat) : Fitted.stage P g (snapshot P m g i) = state P m g i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have a : state P m g (i+1) =
        advanceIf (Fitted.policy P g) (classAnswer m) (state P m g i) := last _ _ _ _
    rw [← ih,← tickEq] at a
    unfold snapshot
    rw [a]
    rfl
theorem reachedAt (i : Nat) : Fitted.reached P g (classAnswer m) (snapshot P m g i) := by
  unfold Fitted.reached
  rw [same]
  exact driven Reach.init i
theorem successor (i : Nat) : snapshot P m g (i+1) = tick P m g (snapshot P m g i) := by
  have a : state P m g (i+1) =
      advanceIf (Fitted.policy P g) (classAnswer m) (state P m g i) := last _ _ _ _
  rw [← same P m g i,← tickEq] at a
  exact congrArg startStage a
theorem move (w : Width g) (i : Nat) :
    Executes (machine P m) (bank P g (snapshot P m g i) r) (bank P g (snapshot P m g (i+1)) r) := by
  rw [successor]
  exact step P m g _ r w (reachedAt P m g i)
#print axioms same
#print axioms reachedAt
#print axioms successor
#print axioms move
end SatReview.Gen.Hist.VM.Steady

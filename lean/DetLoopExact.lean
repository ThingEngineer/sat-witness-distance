import DetLoopWalk
namespace SatReview.Gen.Hist.VM.DetLoop
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
open SatReview.Gen.Hist.VM.Steady
variable {α : Exponent} {n : Nat} (P : Fitted.Plan α) (m : Program) (g : CNF n)
def fee := applyBudget (Forge.price (DetLoop.code P m)) spaceFee
def machine : Piece := ⟨(DetLoop.code P m).code,(fee P m).clock⟩
def final := finalState (Fitted.fuel P g) (Fitted.policy P g) (classAnswer m) (Fitted.base P g)
def output (r : Bank) := Steady.bank P g (startStage (final P m g)) ([]::r)
theorem stateEq : Fitted.stage P g (startStage (final P m g)) = final P m g :=
  Steady.same P m g (count P g)
theorem execute (r : Bank) (w : Width g) :
    Executes (DetLoop.machine P m) (DetLoop.input P g r) (DetLoop.output P m g r) := by
  have a := DetLoop.walk P m g r w (count P g) 0 rfl
  have l := (DetLoop.fits P g r).right.right
  have j := Forge.Walk.exit (Steady.bank P g (snapshot P m g (count P g)) []) [] r a
    (Nat.le_trans l (Nat.le_add_left _ _))
  exact j.sound.grow (Nat.le_trans ((DetLoop.code P m).paid.covers (room (size P g r)))
    ((fee P m).covers _))
theorem exactHistory (r : Bank) (w : Width g) (coins : Bits) :
    run (Flow.program (DetLoop.machine P m)) (VM.pack (arena (DetLoop.input P g r))) coins =
      (true,VM.pack (arena (DetLoop.output P m g r))) :=
  Flow.execute (DetLoop.execute P m g r w) coins
#print axioms stateEq
#print axioms execute
#print axioms exactHistory
end SatReview.Gen.Hist.VM.DetLoop

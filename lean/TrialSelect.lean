import TrialPickLoop
namespace SatReview.Gen.Hist.VM.Trial
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start
namespace Pick
variable (a : Pick)
def entry (g z o t : Bits) :=
  staging g (valKey a.i) (digitsOf a.c) z o t [] (pack a.xs []) [] (pack a.ys [])
def finish (g z o t : Bits) :=
  staging (tape a.records g) (valKey a.circuit.next) (digitsOf a.c) z o t
    (pack a.circuit.value.reverse []) [] [] []

theorem exactPick {d : Nat} (h : a.Room d) (g z o t : Bits) (r : Bank) :
    Good d (each 15 pickStep) (a.entry g z o t ++ (markers a.w [false]::r))
      (a.finish g z o t ++ ([]::r)) := by
  have px : a.xs.drop a.w = [] := consumed _
  have py : a.ys.drop a.w = [] := by rw [← h.size]; exact consumed _
  have eqn : a.finish g z o t = a.state a.w g z o t := by
    rw [finish,recordEq,indexEq,wordEq,Job.sameBus,state,px,py,pack]
  rw [eqn]
  exact Forge.Walk.exit (a.state a.w g z o t) [] r
    (h.loop a.w (Nat.le_refl _) g z o t [false] r) h.width
end Pick
#print axioms Pick.exactPick
end SatReview.Gen.Hist.VM.Trial

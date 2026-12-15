import TrialPickRoom
namespace SatReview.Gen.Hist.VM.Trial
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start
namespace Pick
def state (a : Pick) (j : Nat) (g z o t : Bits) :=
  staging (tape (a.logAt j) g) (valKey (a.keyAt j)) (digitsOf a.c) z o t
    (pack (a.D j) []) (pack (a.xs.drop j) []) [] (pack (a.ys.drop j) [])
variable {a : Pick} {d : Nat}
theorem Room.step (h : a.Room d) {j : Nat} (l : j < a.w) (g z o t : Bits) (r : Bank) :
    Good d pickStep (a.state j g z o t ++ r) (a.state (j+1) g z o t ++ r) := by
  have hn := h.below l
  rw [fresh] at hn
  have u := nextFrame a.xs j a.p.zero l
  have m : j < a.ys.length := by rw [h.size]; exact l
  have v := nextFrame a.ys j a.p.zero m
  rw [state,state,logEq,tapeJoin,fresh,diffEq,u.left,v.left]
  exact pickStepOk (a.keyAt j) a.c (a.X j) (a.Y j)
    (tape (a.logAt j) g) z o t (pack (a.D j) []) (pack (a.xs.drop (j+1)) [])
    (pack (a.ys.drop (j+1)) []) r h.control (h.inputs _ u.right) (h.other _ v.right) hn

theorem Room.loop (h : a.Room d) (j : Nat) (l : j ≤ a.w) (g z o t m : Bits) (r : Bank) :
    Forge.Walk d 15 pickStep j (a.state 0 g z o t ++ (markers j m::r))
      (a.state j g z o t ++ (m::r)) := by
  induction j generalizing m with
  | zero => exact Forge.Walk.nil _ _ _ _
  | succ j ih =>
    rw [← markersSucc]
    exact (ih (Nat.le_of_succ_le l) (true::m)).append
      (once (a.state j g z o t) m r (h.step l g z o t (m::r)))
end Pick
#print axioms Pick.Room.step
#print axioms Pick.Room.loop
end SatReview.Gen.Hist.VM.Trial

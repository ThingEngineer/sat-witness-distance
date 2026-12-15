import TrialSpace
namespace SatReview.Gen.Hist.VM.Trial
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start
namespace Job
def state (a : Job) (j : Nat) (g : Bits) :=
  cells a.e (a.keyAt j) (a.C j) (tape (a.logAt j) g) (remaining a.v j)
    (pack (a.D j) []) (pack (a.xs.drop j) []) (pack (a.saved j) [])

variable {a : Job} {d : Nat}
theorem Room.step (h : a.Room d) {j : Nat} (l : j < a.w) (g : Bits) (r : Bank) :
    Good d (oneDigit a.sub) (a.state j g ++ r) (a.state (j+1) g ++ r) := by
  have t := h.below l
  rw [fresh] at t
  have u := nextFrame a.xs j a.z.zero l
  cases h.carry (Nat.le_of_lt l) with
  | intro c b =>
    rw [state,state,logEq _ _ l,tapeJoin,fresh,carryEq,diffEq,saved,u.left,b.left]
    exact oneDigitOk h.constants a.sub (a.keyAt j) c a.v j (a.X j)
      (tape (a.logAt j) g) (pack (a.D j) []) (pack (a.xs.drop (j+1)) [])
      (pack (a.saved j) []) r (h.inputs _ u.right) b.right t

theorem Room.loop (h : a.Room d) (j : Nat) (l : j ≤ a.w) (g m : Bits) (r : Bank) :
    Forge.Walk d 14 (oneDigit a.sub) j (a.state 0 g ++ (markers j m::r))
      (a.state j g ++ (m::r)) := by
  induction j generalizing m with
  | zero => exact Forge.Walk.nil _ _ _ _
  | succ j ih =>
    rw [← markersSucc]
    exact (ih (Nat.le_of_succ_le l) (true::m)).append
      (once (a.state j g) m r (h.step l g (m::r)))
end Job
#print axioms Job.Room.step
#print axioms Job.Room.loop
end SatReview.Gen.Hist.VM.Trial

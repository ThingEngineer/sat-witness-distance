import TrialPickLog
namespace SatReview.Gen.Hist.VM.Trial
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start
namespace Pick
variable {a : Pick} {d : Nat}
structure Room (a : Pick) (d : Nat) : Prop where
  control : Fits d a.c
  size : a.ys.length = a.w
  other : Ready d a.ys
  keys : K (a.keyAt a.w) ≤ d
  inputs : Ready d a.xs
  width : a.w ≤ d

theorem Room.below (h : a.Room d) {j : Nat} (l : j ≤ a.w) :
    K (a.keyAt j) ≤ d :=
  Nat.le_trans (kMono (Nat.add_le_add_left (Nat.mul_le_mul_left 3 l) a.i)) h.keys

theorem Room.result (h : a.Room d) {j : Nat} (l : j ≤ a.w) :
    Ready d (a.D j) ∧ (a.D j).length = j := by
  induction j with
  | zero => exact ⟨emptyReady _,rfl⟩
  | succ j ih =>
    have t := h.below l
    rw [fresh] at t
    have b := ih (Nat.le_of_succ_le l)
    rw [diffEq,List.length_cons,b.right]
    exact ⟨readyCons (plainFits (Start.earlier t)) b.left,rfl⟩
end Pick
#print axioms Pick.Room.below
#print axioms Pick.Room.result
end SatReview.Gen.Hist.VM.Trial

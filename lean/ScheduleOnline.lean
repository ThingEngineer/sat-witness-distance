import ScheduleClient
namespace SatReview.Gen.Hist.VM.Schedule
open Names Iso Aff Selector
variable {C : Client} {p : Params} {c : Clock} {L j : Nat} {x y b : Bits}

def onlineTime (C : Client) (p : Params) (x y : Bits) :=
  (setupFee p).clock.bound y.length +
    serviceTime (allot p y) (C.perStep.bound x.length) (rounds p y) +
    C.exitTime.bound x.length

theorem onlineRun (a : ClientRuns C p c L) (h : ReadyFor c L x y b j) :
    Route (branch C p) (sliced 0 x y b j (zeros (C.extra+5))) (onlineTime C p x y)
      (trialReturn (branch C p) (C.extra+6) j x (answer C p x j y b)) := by
  have r := a x y b j h
  have s := setupRun p (packet x y b j) (seed C)
  have f := processRun r.right.left (rounds p y) (seed C) b [] r.left
  have u := s.thenRun f.left
  have e := r.right.right _ _ f.right (dropAtMost b (total p y))
  exact follow u e

open Iso.Budget
def perPacket (d : Clock) := applyBudget d (clockBudget packetClock)

def onlineFee (C : Client) (p : Params) :=
  let a := perPacket (setupFee p).clock
  let t := perPacket (splitFee (getAllot p).size).clock
  let n := perPacket (getRounds p).size.clock
  let w := (((fixed 1).add (t.add (clockBudget C.perStep))).add (fixed 1)).mul n
  (a.add (w.add (fixed 1))).add (clockBudget C.exitTime)

theorem onlineBound (C : Client) (p : Params) (u : y.length ≤ packetClock.bound x.length) :
    onlineTime C p x y ≤ (onlineFee C p).clock.bound x.length := by
  have a := monotoneClock (setupFee p).clock u
  have t := Nat.le_trans ((splitFee (getAllot p).size).pays y) (monotoneClock _ u)
  have n := Nat.le_trans ((getRounds p).size.pays y) (monotoneClock _ u)
  have e := Nat.add_le_add_right (Nat.add_le_add_left
    (Nat.add_le_add_right t (C.perStep.bound x.length)) 1) 1
  have v := Nat.add_le_add_right (Nat.mul_le_mul e n) 1
  exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add a v) _) ((onlineFee C p).covers _)

theorem onlineBranch (a : ClientRuns C p c L) :
    BranchRuns c L true (branch C p) C.extra (onlineFee C p).clock (answer C p) := by
  constructor
  · intro x j y _ b z e
    rw [← tapeLaw C p x j y b z e]
    exact dropAtMost _ _
  · intro x j y b h l u v
    exact (onlineRun a ⟨h,l,u,v⟩).weaken (onlineBound C p u)
#print axioms onlineRun
#print axioms onlineBound
#print axioms onlineBranch
end SatReview.Gen.Hist.VM.Schedule

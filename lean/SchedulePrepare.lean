import ScheduleBuild
namespace SatReview.Gen.Hist.VM.Schedule
open Names Iso Aff Selector
-- Count row bits without discarding the scale in register 8.
def countWidth : Listing := [.take 4 2 1 1,.put 9 false 0]

theorem widthRun (h : Head) (a : Bits) (d k : Nat) (r : Bank) :
    Runs countWidth (work h a [] d k r) (2*a.length+1)
      (work h [] [] d (a.length+k) r) := by
  have l : At countWidth 0 (.take 4 2 1 1) := rfl
  induction a generalizing k with
  | nil =>
    rw [List.length_nil,Nat.zero_add k]
    exact pull4 l _ _ _ _ [] _
  | cons v a ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm (2*a.length),Nat.add_assoc,
      Nat.succ_add a.length k]
    have t := pull4 l h.x h.y h.tape h.level (v::a) ([]::[]::[]::tally d::tally k::r)
    have u := Route.one (Step.put [h.x,h.y,h.tape,h.level,a,[],[],[],tally d] (tally k) r
      (show At countWidth 1 (.put 9 false 0) from rfl))
    cases v <;> exact (t.join u).join (ih (k+1))

def prepare := connect (connect parser rowCode) countWidth

def prepareFee := (clockBudget (selectClock 0)).add
  (((Budget.fixed 2).mul (clockBudget widthFee.clock)).add (Budget.fixed 1))

theorem prepareRun (h : Head) (r : Bank) :
    Runs prepare (start h r) (prepareFee.clock.bound h.y.length) (cell h 0 [] r) := by
  let d := span h.y
  let u := widthCap 0 d
  let z := tally (counts h.y).fst::r
  have l : (rowBits d).length = width h.y := rowWidth _ _
  have a := (parseRun h r).thenRun (rowRun h z d u (Nat.le_add_left _ _))
  have b := widthRun h (rowBits d) d 0 z
  rw [l] at b
  have e : parseTime h.y.length + Selector.rowTime u ≤ (selectClock 0).bound h.y.length :=
    Nat.le_trans (Nat.add_le_add_left (Nat.le_add_right (Selector.rowTime u) (thresholdTime u)) (parseTime h.y.length)) (selectCost 0 h.y)
  have t := Nat.succ_le_succ (Nat.mul_le_mul_left 2 (widthFee.pays h.y))
  exact ((a.grow e).thenRun (b.grow t)).grow (prepareFee.covers h.y.length)

def setup (p : Params) := connect prepare (build p)
def setupFee (p : Params) := (clockBudget prepareFee.clock).add (clockBudget (buildFee p).clock)

theorem setupRun (p : Params) (h : Head) (r : Bank) :
    Runs (setup p) (start h r) ((setupFee p).clock.bound h.y.length) (armed p h r) :=
  ((prepareRun h r).thenRun (buildRun p h r)).grow ((setupFee p).covers h.y.length)
#print axioms widthRun
#print axioms prepareRun
#print axioms setupRun
end SatReview.Gen.Hist.VM.Schedule

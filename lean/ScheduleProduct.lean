import ScheduleSave
namespace SatReview.Gen.Hist.VM.Schedule
open Names Iso Aff Selector
def inc := push 4 false
def repeatAdd := connect fan restore6
def repTime (n : Nat) := 3*n+1+(2*n+1)
def product := connect (cycle repeatAdd) (connect drain4 restore5)
def productTime (a b : Nat) := loopCost (repTime b) a + (b+1+(2*(a*b)+1))

variable (h : Head) (s : Bits) (r : Bank)
theorem incRun (b : Nat) : Runs inc (mem h b 0 s r) 1 (mem h (b+1) 0 s r) :=
  pushRun [h.x,h.y,h.tape,h.level] (tally b) ([]::[]::s::r) false

theorem addRun (a b : Nat) :
    Runs (cycle inc) (mem h b 0 (counter a s) r) (loopCost 1 a) (mem h (a+b) 0 s r) := by
  induction a generalizing b with
  | zero => rw [Nat.zero_add]; exact cycleEnd _ _ _ _ _ _
  | succ a ih =>
    rw [loopTick,Nat.succ_add a b]
    exact cycleStep (incRun h (counter a s) r b) (ih (b+1))

theorem repeatAddRun (b j : Nat) :
    Runs repeatAdd (mem h b j s r) (repTime b) (mem h b (j+b) s r) := by
  have t := fanRun h b j 0 s r
  have u := restore6Run h b 0 (j+b) s r
  rw [Nat.zero_add] at t u
  exact t.thenRun u

theorem multiplyRun (a b j : Nat) :
    Runs (cycle repeatAdd) (mem h b j (counter a s) r)
      (loopCost (repTime b) a) (mem h b (j+a*b) s r) := by
  induction a generalizing j with
  | zero => rw [Nat.zero_mul]; exact cycleEnd _ _ _ _ _ _
  | succ a ih =>
    rw [loopTick,Nat.succ_mul,Nat.add_comm (a*b),← Nat.add_assoc]
    exact cycleStep (repeatAddRun h (counter a s) r b j) (ih (j+b))

theorem productRun (a b : Nat) :
    Runs product (mem h b 0 (counter a s) r) (productTime a b) (mem h (a*b) 0 s r) := by
  have t := multiplyRun h s r a b 0
  have u := restore5Run h (a*b) 0 0 s r
  rw [Nat.zero_add] at t u
  have d := drain4Run h b (a*b) 0 s r
  rw [Nat.one_mul] at d
  exact t.thenRun (d.thenRun u)
#print axioms incRun
#print axioms addRun
#print axioms repeatAddRun
#print axioms multiplyRun
#print axioms productRun
end SatReview.Gen.Hist.VM.Schedule

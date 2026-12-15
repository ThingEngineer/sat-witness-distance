import ScheduleTransfer
namespace SatReview.Gen.Hist.VM.Schedule
open Names Iso Aff Selector
def ticks : Nat → Bits → Bits
  | 0,s => s
  | n+1,s => false::ticks n s

theorem tickShift (n : Nat) (s : Bits) : ticks n (false::s) = false::ticks n s := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (List.cons false) ih

theorem tickCounter (n : Nat) (s : Bits) : ticks n (true::s) = counter n s := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (List.cons false) ih

def stash : Listing := [.take 4 2 1 1, .put 7 false 0]

theorem stashRun (h : Head) (n b c : Nat) (s : Bits) (r : Bank) :
    Runs stash (h.x::h.y::h.tape::h.level::(tally n)::(tally b)::(tally c)::s::r) (2*n+1)
      (h.x::h.y::h.tape::h.level::[]::(tally b)::(tally c)::(ticks n s)::r) := by
  induction n generalizing s with
  | zero => exact (pull4 (show At stash 0 (.take 4 2 1 1) from rfl) h.x h.y h.tape h.level [] ((tally b)::(tally c)::s::r))
  | succ n ih =>
    rw [Nat.mul_succ,Nat.add_comm (2*n),Nat.add_assoc]
    rw [ticks,← tickShift]
    exact ((pull4 (show At stash 0 (.take 4 2 1 1) from rfl) h.x h.y h.tape h.level (tally (n+1)) ((tally b)::(tally c)::s::r)).join (push7 (show At stash 1 (.put 7 false 0) from rfl) h.x h.y h.tape h.level (tally n) (tally b) (tally c) s (r))).join (ih (false::s))

def saveCount := connect (push 7 true) stash
def saveTime (n : Nat) := 1+(2*n+1)

theorem saveCountRun (h : Head) (a : Nat) (s : Bits) (r : Bank) :
    Runs saveCount (mem h a 0 s r) (saveTime a) (mem h 0 0 (counter a s) r) := by
  have p := pushRun [h.x,h.y,h.tape,h.level,tally a,[],[]] s r true
  have t := stashRun h a 0 0 (true::s) r
  rw [tickCounter] at t
  exact p.thenRun t
#print axioms tickShift
#print axioms tickCounter
#print axioms stashRun
#print axioms saveCountRun
end SatReview.Gen.Hist.VM.Schedule

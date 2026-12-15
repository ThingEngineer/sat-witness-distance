import ScheduleRepeat
namespace SatReview.Gen.Hist.VM.Schedule
open Names Iso Aff Selector
def fan : Listing := [.take 4 3 1 1, .put 5 false 2, .put 6 false 0]

theorem fanRun (h : Head) (n b c : Nat) (s : Bits) (r : Bank) :
    Runs fan (h.x::h.y::h.tape::h.level::(tally n)::(tally b)::(tally c)::s::r) (3*n+1)
      (h.x::h.y::h.tape::h.level::[]::(tally (b+n))::(tally (c+n))::s::r) := by
  induction n generalizing b c with
  | zero => exact (pull4 (show At fan 0 (.take 4 3 1 1) from rfl) h.x h.y h.tape h.level [] ((tally b)::(tally c)::s::r))
  | succ n ih =>
    rw [Nat.mul_succ,Nat.add_comm (3*n),Nat.add_assoc,
      Nat.add_succ b n,← Nat.succ_add b n,Nat.add_succ c n,← Nat.succ_add c n]
    exact (((pull4 (show At fan 0 (.take 4 3 1 1) from rfl) h.x h.y h.tape h.level (tally (n+1)) ((tally b)::(tally c)::s::r)).join (push5 (show At fan 1 (.put 5 false 2) from rfl) h.x h.y h.tape h.level (tally n) (tally b) ((tally c)::s::r))).join (push6 (show At fan 2 (.put 6 false 0) from rfl) h.x h.y h.tape h.level (tally n) (false::(tally b)) (tally c) (s::r))).join (ih (b+1) (c+1))

def twice : Listing := [.take 4 3 1 1, .put 5 false 2, .put 5 false 0]

theorem twiceRun (h : Head) (n b c : Nat) (s : Bits) (r : Bank) :
    Runs twice (h.x::h.y::h.tape::h.level::(tally n)::(tally b)::(tally c)::s::r) (3*n+1)
      (h.x::h.y::h.tape::h.level::[]::(tally (b+2*n))::(tally c)::s::r) := by
  induction n generalizing b with
  | zero => exact (pull4 (show At twice 0 (.take 4 3 1 1) from rfl) h.x h.y h.tape h.level [] ((tally b)::(tally c)::s::r))
  | succ n ih =>
    rw [Nat.mul_succ,Nat.add_comm (3*n),Nat.add_assoc,
      Nat.mul_succ,← Nat.add_assoc b,Nat.add_right_comm b (2*n) 2]
    exact (((pull4 (show At twice 0 (.take 4 3 1 1) from rfl) h.x h.y h.tape h.level (tally (n+1)) ((tally b)::(tally c)::s::r)).join (push5 (show At twice 1 (.put 5 false 2) from rfl) h.x h.y h.tape h.level (tally n) (tally b) ((tally c)::s::r))).join (push5 (show At twice 2 (.put 5 false 0) from rfl) h.x h.y h.tape h.level (tally n) (false::(tally b)) ((tally c)::s::r))).join (ih (b+2))

def restore6 : Listing := [.take 6 2 1 1, .put 4 false 0]

theorem restore6Run (h : Head) (n a b : Nat) (s : Bits) (r : Bank) :
    Runs restore6 (h.x::h.y::h.tape::h.level::(tally a)::(tally b)::(tally n)::s::r) (2*n+1)
      (h.x::h.y::h.tape::h.level::(tally (a+n))::(tally b)::[]::s::r) := by
  induction n generalizing a with
  | zero => exact (pull6 (show At restore6 0 (.take 6 2 1 1) from rfl) h.x h.y h.tape h.level (tally a) (tally b) [] (s::r))
  | succ n ih =>
    rw [Nat.mul_succ,Nat.add_comm (2*n),Nat.add_assoc,
      Nat.add_succ a n,← Nat.succ_add a n]
    exact ((pull6 (show At restore6 0 (.take 6 2 1 1) from rfl) h.x h.y h.tape h.level (tally a) (tally b) (tally (n+1)) (s::r)).join (push4 (show At restore6 1 (.put 4 false 0) from rfl) h.x h.y h.tape h.level (tally a) ((tally b)::(tally n)::s::r))).join (ih (a+1))

def restore5 : Listing := [.take 5 2 1 1, .put 4 false 0]

theorem restore5Run (h : Head) (n a c : Nat) (s : Bits) (r : Bank) :
    Runs restore5 (h.x::h.y::h.tape::h.level::(tally a)::(tally n)::(tally c)::s::r) (2*n+1)
      (h.x::h.y::h.tape::h.level::(tally (a+n))::[]::(tally c)::s::r) := by
  induction n generalizing a with
  | zero => exact (pull5 (show At restore5 0 (.take 5 2 1 1) from rfl) h.x h.y h.tape h.level (tally a) [] ((tally c)::s::r))
  | succ n ih =>
    rw [Nat.mul_succ,Nat.add_comm (2*n),Nat.add_assoc,
      Nat.add_succ a n,← Nat.succ_add a n]
    exact ((pull5 (show At restore5 0 (.take 5 2 1 1) from rfl) h.x h.y h.tape h.level (tally a) (tally (n+1)) ((tally c)::s::r)).join (push4 (show At restore5 1 (.put 4 false 0) from rfl) h.x h.y h.tape h.level (tally a) ((tally n)::(tally c)::s::r))).join (ih (a+1))

def drain4 : Listing := [.take 4 1 0 0]

theorem drain4Run (h : Head) (n b c : Nat) (s : Bits) (r : Bank) :
    Runs drain4 (h.x::h.y::h.tape::h.level::(tally n)::(tally b)::(tally c)::s::r) (1*n+1)
      (h.x::h.y::h.tape::h.level::[]::(tally b)::(tally c)::s::r) := by
  induction n with
  | zero => exact (pull4 (show At drain4 0 (.take 4 1 0 0) from rfl) h.x h.y h.tape h.level [] ((tally b)::(tally c)::s::r))
  | succ n ih =>
    rw [Nat.mul_succ,Nat.add_comm (1*n),Nat.add_assoc]
    exact (pull4 (show At drain4 0 (.take 4 1 0 0) from rfl) h.x h.y h.tape h.level (tally (n+1)) ((tally b)::(tally c)::s::r)).join ih
#print axioms fanRun
#print axioms twiceRun
#print axioms restore6Run
#print axioms restore5Run
#print axioms drain4Run
end SatReview.Gen.Hist.VM.Schedule

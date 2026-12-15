import ScheduleLiteral
namespace SatReview.Gen.Hist.VM.Schedule
open Names Iso Aff Selector
def grab (i : Nat) : Listing :=
  [.take (8+i) 3 1 1,.put 4 false 2,.put 5 false 0]
def putBack (i : Nat) : Listing := [.take 5 2 1 1,.put (8+i) false 0]
def read (i : Nat) := connect (grab i) (putBack i)
def readTime (n : Nat) := 3*n+1+(2*n+1)

def pre (h : Head) (a b : Nat) (s : Bits) (p : Bank) := mem h a b s p

theorem index (h : Head) (a b : Nat) (s : Bits) (p : Bank) :
    (pre h a b s p).length = 8+p.length := by
  rw [Nat.add_comm]
  rfl

variable (h : Head) (s : Bits) (p r : Bank)

theorem grabRun (n a b : Nat) :
    Runs (grab p.length) (mem h a b s (p++(tally n::r))) (3*n+1)
      (mem h (n+a) (n+b) s (p++([]::r))) := by
  induction n generalizing a b with
  | zero =>
    rw [Nat.zero_add a,Nat.zero_add b]
    have t : At (grab p.length) 0 (.take (pre h a b s p).length 3 1 1) := by rw [index]; rfl
    exact Route.one (Step.take (pre h a b s p) [] r t)
  | succ n ih =>
    rw [Nat.mul_succ,Nat.add_comm (3*n),Nat.add_assoc,Nat.succ_add n a,Nat.succ_add n b]
    have t : At (grab p.length) 0 (.take (pre h a b s p).length 3 1 1) := by rw [index]; rfl
    have z := Route.one (Step.take (pre h a b s p) (tally (n+1)) r t)
    have q := (push4 (show At (grab p.length) 1 (.put 4 false 2) from rfl)
      h.x h.y h.tape h.level (tally a) (tally b::[]::s::(p++(tally n::r)))).join
      (push5 (show At (grab p.length) 2 (.put 5 false 0) from rfl) _ _ _ _ _ _ _)
    exact (z.join q).join (ih (a+1) (b+1))

theorem putBackRun (n a b : Nat) :
    Runs (putBack p.length) (mem h a n s (p++(tally b::r))) (2*n+1)
      (mem h a 0 s (p++(tally (n+b)::r))) := by
  induction n generalizing b with
  | zero =>
    rw [Nat.zero_add b]
    exact pull5 (show At (putBack p.length) 0 (.take 5 2 1 1) from rfl) _ _ _ _ _ [] _
  | succ n ih =>
    rw [Nat.mul_succ,Nat.add_comm (2*n),Nat.add_assoc,Nat.succ_add n b]
    have f := pull5 (show At (putBack p.length) 0 (.take 5 2 1 1) from rfl)
      h.x h.y h.tape h.level (tally a) (tally (n+1)) ([]::s::(p++(tally b::r)))
    have t : At (putBack p.length) 1 (.put (pre h a n s p).length false 0) := by rw [index]; rfl
    exact (f.join (Route.one (Step.put (pre h a n s p) (tally b) r t))).join (ih (b+1))

theorem readRun (n : Nat) :
    Runs (read p.length) (mem h 0 0 s (p++(tally n::r))) (readTime n)
      (mem h n 0 s (p++(tally n::r))) :=
  (grabRun h s p r n 0 0).thenRun (putBackRun h s p r n n 0)
#print axioms index
#print axioms grabRun
#print axioms putBackRun
#print axioms readRun
end SatReview.Gen.Hist.VM.Schedule

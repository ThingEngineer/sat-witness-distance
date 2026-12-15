import ScheduleDecode
namespace SatReview.Gen.Hist.VM.Schedule
open Names Iso Aff Selector
def logStore (y : Bits) (r : Bank) (u : Bits) := inputs y (u::r)

theorem logService (h : Head) (t : Nat) (r : Bank) :
    Service record h t (recordTime t) (logStore h.y r) logStep (fun _ _ => True) := by
  intro k x b _ s
  exact ⟨recordRun (replace h (b.drop t)) t (b.take t) (counter k s) x r
    (takeAtMost _ _),True.intro⟩

def logTime (t n : Nat) := serviceTime t (recordTime t) n

theorem traceRun (h : Head) (t n : Nat) (r : Bank) :
    Runs (process record) (mem h t 0 (counter n []) (inputs h.y ([]::r))) (logTime t n)
      (mem (replace h (h.tape.drop (n*t))) t 0 [] (inputs h.y (transcript t n h.tape::r))) :=
  (processRun (logService h t r) n [] h.tape [] True.intro).left

def splitFee {f : Bits → Nat} (a : Cost f) : Cost (fun y => splitTime (f y)) :=
  ((a.linear 4).add (a.linear 2)).add (a.linear 2)

def logFee {f g : Bits → Nat} (a : Cost f) (b : Cost g) : Cost (fun y => logTime (f y) (g y)) :=
  ((splitFee a).add ((Cost.fixed 1).add (a.linear 3))).loop b

def planner (p : Params) := connect (setup p) (process record)
def plannerFee (p : Params) :=
  (clockBudget (setupFee p).clock).add
    (clockBudget (logFee (getAllot p).size (getRounds p).size).clock)

def history (p : Params) (h : Head) := transcript (allot p h.y) (rounds p h.y) h.tape
def paid (p : Params) (h : Head) (r : Bank) :=
  mem (replace h (h.tape.drop (total p h.y))) (allot p h.y) 0 []
    (inputs h.y (history p h::r))

theorem plannerRun (p : Params) (h : Head) (r : Bank) :
    Runs (planner p) (start h ([]::r)) ((plannerFee p).clock.bound h.y.length) (paid p h r) := by
  have v := traceRun h (allot p h.y) (rounds p h.y) r
  have l := (logFee (getAllot p).size (getRounds p).size).pays h.y
  exact ((setupRun p h ([]::r)).thenRun (v.grow l)).grow ((plannerFee p).covers h.y.length)
#print axioms logService
#print axioms traceRun
#print axioms plannerRun
end SatReview.Gen.Hist.VM.Schedule

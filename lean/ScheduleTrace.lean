import ScheduleService
namespace SatReview.Gen.Hist.VM.Schedule
open Names Iso Aff Selector
-- Concrete client. Each block is recorded with its own delimiter. A
-- stack stores newest first, with the bits of each block reversed.
def logCode : Listing :=
  [.take 5 5 1 3,.put 11 false 2,.put 11 true 0,.put 11 true 4,.put 11 true 0]

def record := connect (push 11 false) logCode

def ledger (h : Head) (t : Nat) (a s u : Bits) (r : Bank) :=
  slot h (tally t) a s (inputs h.y (u::r))

def first11 (h : Head) (t : Nat) (a s : Bits) :=
  slot h (tally t) a s (inputs h.y [])

theorem writeLog (h : Head) (t : Nat) (a s u w : Bits) (r : Bank) :
    Runs logCode (ledger h t a s (frame w u) r) (3*a.length+1)
      (ledger h t [] s (frame (rev a w) u) r) := by
  have l : At logCode 0 (.take 5 5 1 3) := rfl
  induction a generalizing w with
  | nil => exact pull5 l _ _ _ _ _ [] _
  | cons v a ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm (3*a.length),Nat.add_assoc]
    have z := pull5 l h.x h.y h.tape h.level (tally t) (v::a)
      ([]::s::inputs h.y (frame w u::r))
    let p := first11 h t a s
    cases v with
    | false =>
      have f := Route.one (Step.put p (frame w u) r (show At logCode 1 (.put 11 false 2) from rfl))
      have g := Route.one (Step.put p (false::frame w u) r (show At logCode 2 (.put 11 true 0) from rfl))
      exact ((z.join f).join g).join (ih (false::w))
    | true =>
      have f := Route.one (Step.put p (frame w u) r (show At logCode 3 (.put 11 true 4) from rfl))
      have g := Route.one (Step.put p (true::frame w u) r (show At logCode 4 (.put 11 true 0) from rfl))
      exact ((z.join f).join g).join (ih (true::w))

def recordTime (t : Nat) := 1+(3*t+1)
def logStep (u a : Bits) := frame (rev a []) u

theorem recordRun (h : Head) (t : Nat) (a s u : Bits) (r : Bank) (l : a.length ≤ t) :
    Runs record (ledger h t a s u r) (recordTime t) (ledger h t [] s (logStep u a) r) :=
  (pushRun (first11 h t a s) u r false).thenRun
    ((writeLog h t a s u [] r).grow (Nat.succ_le_succ (Nat.mul_le_mul_left 3 l)))
#print axioms writeLog
#print axioms recordRun
end SatReview.Gen.Hist.VM.Schedule

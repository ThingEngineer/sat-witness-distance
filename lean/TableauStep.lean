import DetGuestHardness
namespace SatReview.Gen.Hist.VM.Tableau
open Names Iso
def step (c : Code) (s : State) : State :=
  match c.get? s.pc with
  | none => s
  | some op => nextState s false op

def finalBit (c : Code) (s : State) : Bool :=
  match c.get? s.pc with
  | some (.stop v) => v
  | _ => false

def after (c : Code) (s : State) : Nat → State
  | 0 => s
  | n+1 => step c (after c s n)

theorem first (c : Code) (s : State) (n : Nat) :
    after c s (n+1) = after c (step c s) n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (step c) ih

theorem fixed {c : Code} {s : State} (e : step c s = s) (n : Nat) :
    after c s n = s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [after,ih,e]

theorem readout (c : Code) (s : State) (t : Nat) :
    (execute c (t+1) s []).fst = finalBit c (after c s t) := by
  induction t generalizing s with
  | zero =>
    rw [execute,after,finalBit]
    cases c.get? s.pc with
    | none => rfl
    | some op => cases op <;> rfl
  | succ t ih =>
    rw [execute]
    cases e : c.get? s.pc with
    | none =>
      rw [fixed (c:=c) (s:=s) (by rw [step,e]),finalBit,e]
    | some op =>
      rw [first,step,e]
      cases op with
      | stop v =>
        have a : step c s = s := by rw [step,e]; rfl
        exact Eq.symm ((congrArg (finalBit c) (fixed a t)).trans
          (show finalBit c s = v by rw [finalBit,e]))
      | push => exact ih _
      | pop => exact ih _
      | toss => exact ih _
#print axioms first
#print axioms fixed
#print axioms readout
end SatReview.Gen.Hist.VM.Tableau

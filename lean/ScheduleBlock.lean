import ScheduleSplit
namespace SatReview.Gen.Hist.VM.Schedule
open Names Iso Aff Selector
variable (h : Head) (s : Bits) (r : Bank)

theorem refund (t k : Nat) (v : Bits) :
    Route splitCode ⟨5,regs h (tally k) (tally t) v s r⟩ (2*t+1)
      ⟨7,regs h (tally (t+k)) [] v s r⟩ := by
  have a : At splitCode 5 (.take 5 7 6 6) := rfl
  induction t generalizing k with
  | zero =>
    rw [Nat.zero_add k]
    exact pull5 a _ _ _ _ _ [] _
  | succ t ih =>
    rw [Nat.mul_succ,Nat.add_comm (2*t),Nat.add_assoc,Nat.succ_add t k]
    have u := pull5 a h.x h.y h.tape h.level (tally k) (tally (t+1)) (v::s::r)
    exact (u.join (push4 (show At splitCode 6 (.put 4 false 5) from rfl) _ _ _ _ _ _)).join (ih (k+1))

theorem backward (t : Nat) (v w : Bits) :
    Route splitCode ⟨7,regs h (tally t) w v s r⟩ (2*v.length+1)
      ⟨10,slot h (tally t) (rev v w) s r⟩ := by
  have a : At splitCode 7 (.take 6 10 8 9) := rfl
  induction v generalizing w with
  | nil => exact pull6 a _ _ _ _ _ _ [] _
  | cons b v ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm (2*v.length),Nat.add_assoc]
    have u := pull6 a h.x h.y h.tape h.level (tally t) w (b::v) (s::r)
    cases b with
    | false => exact (u.join (push5 (show At splitCode 8 (.put 5 false 7) from rfl) _ _ _ _ _ _ _)).join (ih _)
    | true => exact (u.join (push5 (show At splitCode 9 (.put 5 true 7) from rfl) _ _ _ _ _ _ _)).join (ih _)

def splitTime (t : Nat) := 4*t+1+(2*t+1)+(2*t+1)

theorem splitRun (t : Nat) :
    Runs splitCode (mem h t 0 s r) (splitTime t)
      (slot (replace h (h.tape.drop t)) (tally t) (h.tape.take t) s r) := by
  let g := replace h (h.tape.drop t)
  have a := forward h s r t 0 h.tape []
  have b := refund g s r t 0 (rev (h.tape.take t) [])
  have c := backward g s r t (rev (h.tape.take t) []) []
  rw [revLen,List.length_nil,Nat.add_zero,undo] at c
  exact (a.join b).join (c.weaken (Nat.succ_le_succ (Nat.mul_le_mul_left 2 (takeAtMost _ _))))
#print axioms refund
#print axioms backward
#print axioms splitRun
end SatReview.Gen.Hist.VM.Schedule

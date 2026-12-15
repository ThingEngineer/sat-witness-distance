import SelectMultiply
namespace SatReview.Gen.Hist.VM.Selector
open Names Iso Aff
def reuse : Listing :=
  [.take 4 1 0 0, .take 5 4 2 3, .put 6 false 1, .put 6 true 1,
   .take 6 7 5 6, .put 4 false 4, .put 4 true 4,
   .take 9 9 8 8, .put 8 false 7]

variable (h : Head) (a b u : Bits) (r : Bank)
theorem forgetA :
    Route reuse ⟨0,regs h a b [] [] r⟩ (a.length+1) ⟨1,regs h [] b [] [] r⟩ := by
  have l : At reuse 0 (.take 4 1 0 0) := rfl
  induction a with
  | nil => exact pull4 l _ _ _ _ [] _
  | cons x a ih =>
    rw [List.length_cons,Nat.add_comm (Nat.succ a.length)]
    have t := pull4 l h.x h.y h.tape h.level (x::a) (b::[]::[]::r)
    cases x <;> exact t.join ih

theorem saveB :
    Route reuse ⟨1,regs h [] b u [] r⟩ (2*b.length+1) ⟨4,regs h [] [] (rev b u) [] r⟩ := by
  have l : At reuse 1 (.take 5 4 2 3) := rfl
  induction b generalizing u with
  | nil => exact pull5 l _ _ _ _ [] [] _
  | cons x b ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm (2*b.length),Nat.add_assoc]
    have t := pull5 l h.x h.y h.tape h.level [] (x::b) (u::[]::r)
    cases x with
    | false => exact (t.join (push6 (show At reuse 2 (.put 6 false 1) from rfl) _ _ _ _ _ _ _ _)).join (ih _)
    | true => exact (t.join (push6 (show At reuse 3 (.put 6 true 1) from rfl) _ _ _ _ _ _ _ _)).join (ih _)

theorem moveB :
    Route reuse ⟨4,regs h a [] u [] r⟩ (2*u.length+1) ⟨7,regs h (rev u a) [] [] [] r⟩ := by
  have l : At reuse 4 (.take 6 7 5 6) := rfl
  induction u generalizing a with
  | nil => exact pull6 l _ _ _ _ _ _ [] _
  | cons x u ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm (2*u.length),Nat.add_assoc]
    have t := pull6 l h.x h.y h.tape h.level a [] (x::u) ([]::r)
    cases x with
    | false => exact (t.join (push4 (show At reuse 5 (.put 4 false 4) from rfl) _ _ _ _ _ _)).join (ih _)
    | true => exact (t.join (push4 (show At reuse 6 (.put 4 true 4) from rfl) _ _ _ _ _ _)).join (ih _)

theorem restoreCount (n k : Nat) :
    Route reuse ⟨7,work h a [] k n r⟩ (2*n+1) ⟨9,work h a [] (n+k) 0 r⟩ := by
  have l : At reuse 7 (.take 9 9 8 8) := rfl
  induction n generalizing k with
  | zero =>
    rw [Nat.zero_add k]
    exact Route.one (Step.take [h.x,h.y,h.tape,h.level,a,[],[],[],tally k] [] r l)
  | succ n ih =>
    rw [Nat.mul_succ,Nat.add_comm (2*n),Nat.add_assoc,Nat.succ_add n k]
    have t := Route.one (Step.take [h.x,h.y,h.tape,h.level,a,[],[],[],tally k] (tally (n+1)) r l)
    have e := Route.one (Step.put [h.x,h.y,h.tape,h.level,a,[],[],[]] (tally k) (tally n::r)
      (show At reuse 8 (.put 8 false 7) from rfl))
    exact (t.join e).join (ih (k+1))

def reuseTime (w : Nat) := w+1+(2*w+1)+(2*w+1)+(2*w+1)

theorem reuseRun (n w : Nat) (l : a.length ≤ w) (t : b.length ≤ w) (e : n ≤ w) :
    Runs reuse (work h a b 0 n r) (reuseTime w) (work h b [] n 0 r) := by
  let v := ([] : Bits)::tally n::r
  have z := moveB h [] (rev b []) v
  rw [revLen,List.length_nil,Nat.add_zero,undo] at z
  have p := Nat.succ_le_succ (Nat.mul_le_mul_left 2 t)
  have g := Nat.succ_le_succ (Nat.mul_le_mul_left 2 e)
  exact ((((forgetA h a b v).join (saveB h b [] v)).join z).join (restoreCount h b r n 0)).weaken
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.succ_le_succ l) p) p) g)
#print axioms forgetA
#print axioms saveB
#print axioms moveB
#print axioms restoreCount
#print axioms reuseRun
end SatReview.Gen.Hist.VM.Selector

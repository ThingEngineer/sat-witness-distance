import VerifierClock
namespace SatReview.Gen.Hist.VM
open Names
theorem positiveTally {t i : Nat} {E : Bits → Prop} (h : Tally t E i) (p : 0 < i) :
    ∃ b : Bits, b.length = t ∧ E b := by
  induction t generalizing E i with
  | zero =>
    rw [Tally] at h
    cases h with
    | inl u => exact ⟨[],rfl,u.left⟩
    | inr u => rw [u.right] at p; exact False.elim (Nat.lt_irrefl 0 p)
  | succ t ih =>
    rw [Tally] at h
    cases h with
    | intro a u =>
      cases u with
      | intro b v =>
        cases Nat.eq_zero_or_pos a with
        | inl e =>
          rw [v.right.right,e,Nat.zero_add] at p
          cases ih v.right.left p with
          | intro r z => exact ⟨true::r,congrArg Nat.succ z.left,z.right⟩
        | inr l =>
          cases ih v.left l with
          | intro r z => exact ⟨false::r,congrArg Nat.succ z.left,z.right⟩

theorem winningTape {t : Nat} {E : Bits → Prop} (h : AtLeast 1 2 t E) :
    ∃ b : Bits, b.length = t ∧ E b := by
  cases h with
  | intro i u =>
    apply positiveTally u.left
    cases Nat.eq_zero_or_pos i with
    | inr p => exact p
    | inl e =>
      have v := u.right
      rw [e,Nat.mul_zero,Nat.one_mul,tapeCard] at v
      exact False.elim (Nat.not_le_of_gt (powPos _) v)

theorem extendAccept (c : Code) (w z : Bits) (s : State)
    (h : (execute c w.length s w).fst = true) :
    (execute c (w.length+z.length) s (w++z)).fst = true := by
  induction w generalizing s with
  | nil => cases h
  | cons b t ih =>
    rw [List.length_cons,execute] at h
    rw [List.length_cons,Nat.succ_add,execute]
    cases e : c.get? s.pc with
    | none => rw [e] at h; cases h
    | some op =>
      rw [e] at h
      cases op with
      | stop => exact h
      | push d v j => exact ih (nextState s b (.push d v j)) h
      | pop d a l r => exact ih (nextState s b (.pop d a l r)) h
      | toss l r => exact ih (nextState s b (.toss l r)) h

theorem tallyLen (n : Nat) : (tally n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih
#print axioms positiveTally
#print axioms winningTape
#print axioms extendAccept
#print axioms tallyLen
end SatReview.Gen.Hist.VM

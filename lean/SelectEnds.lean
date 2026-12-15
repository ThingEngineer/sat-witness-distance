import SelectBorrow
namespace SatReview.Gen.Hist.VM.Selector
open Names Iso Aff
def result (h : Head) (v : Bool) (r : Bank) :=
  regs h (finalBit v) [] [] [] ([]::[]::[]::r)

theorem directExit (h : Head) (b : Bits) (r : Bank) :
    Route compareCode ⟨6,cmp h b 0 0 r⟩ (b.length+1) ⟨10,result h false r⟩ := by
  have t : At compareCode 6 (.take 5 10 6 6) := rfl
  induction b with
  | nil => exact pull5 t _ _ _ _ [] [] _
  | cons x b ih =>
    rw [List.length_cons,Nat.add_comm (Nat.succ b.length)]
    have a := pull5 t h.x h.y h.tape h.level [] (x::b) ([]::[]::[]::[]::[]::r)
    cases x <;> exact a.join ih

def beforeN (h : Head) (b : Bits) : Bank :=
  [h.x,h.y,h.tape,h.level,[],b,[],[],[],[]]

theorem drainN (h : Head) (n : Nat) (r : Bank) :
    Route compareCode ⟨8,cmp h [] 0 n r⟩ (n+1) ⟨9,cmp h [] 0 0 r⟩ := by
  have l : At compareCode 8 (.take 10 9 8 8) := rfl
  induction n with
  | zero => exact Route.one (Step.take (beforeN h []) [] r l)
  | succ n ih =>
    rw [Nat.add_comm (Nat.succ n)]
    exact (Route.one (Step.take (beforeN h []) (tally (n+1)) r l)).join ih

theorem drainOnes (h : Head) (k n : Nat) (r : Bank) :
    Route compareCode ⟨7,cmp h [] k n r⟩ (k+1) ⟨8,cmp h [] 0 n r⟩ := by
  have l : At compareCode 7 (.take 6 8 7 7) := rfl
  induction k with
  | zero => exact pull6 l _ _ _ _ [] [] [] _
  | succ k ih =>
    rw [Nat.add_comm (Nat.succ k)]
    exact (pull6 l _ _ _ _ [] [] (ones (k+1)) _).join ih

theorem voteExit (h : Head) (k n : Nat) (r : Bank) :
    Route compareCode ⟨7,cmp h [] k n r⟩ (k+1+(n+1)+1) ⟨10,result h true r⟩ :=
  ((drainOnes h k n r).join (drainN h n r)).join
    (push4 (show At compareCode 9 (.put 4 true 10) from rfl) _ _ _ _ _ _)

def enough (t n : Nat) : Bool := if t < n then true else false

theorem enoughStep (t n : Nat) : enough (t+1) (n+1) = enough t n := by
  unfold enough
  cases Nat.lt_or_ge t n with
  | inl e => rw [if_pos e,if_pos (Nat.succ_lt_succ e)]
  | inr e =>
    rw [if_neg (fun l => Nat.not_le_of_gt l e),if_neg (fun l => Nat.not_le_of_gt l (Nat.succ_le_succ e))]
#print axioms directExit
#print axioms drainN
#print axioms drainOnes
#print axioms voteExit
#print axioms enoughStep
end SatReview.Gen.Hist.VM.Selector

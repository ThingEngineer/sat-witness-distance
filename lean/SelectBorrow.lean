import SelectConstant
namespace SatReview.Gen.Hist.VM.Selector
open Names Iso Aff
-- Registers 5, 6, 10 hold the binary threshold minus one, the borrow
-- stack, and the unary arity. An underflow selects voting.
def compareCode : Listing :=
  [.take 10 6 1 1, .take 5 7 2 3, .put 6 true 1, .put 5 false 4,
   .take 6 0 5 5, .put 5 true 4, .take 5 10 6 6, .take 6 8 7 7,
   .take 10 9 8 8, .put 4 true 10]

def cmp (h : Head) (b : Bits) (k n : Nat) (r : Bank) :=
  regs h [] b (ones k) [] ([]::[]::tally n::r)

def borrowTime (w : Nat) := 4*w+2

theorem unroll (h : Head) (b : Bits) (k n : Nat) (r : Bank) :
    Route compareCode ⟨4,cmp h b (k+1) n r⟩ 2 ⟨4,cmp h (true::b) k n r⟩ := by
  have t := pull6 (show At compareCode 4 (.take 6 0 5 5) from rfl)
    h.x h.y h.tape h.level [] b (ones (k+1)) ([]::[]::[]::tally n::r)
  exact t.join (push5 (show At compareCode 5 (.put 5 true 4) from rfl) _ _ _ _ _ _ _)

theorem borrow (h : Head) (b : Bits) (k n : Nat) (r : Bank) :
    (val b = 0 ∧ Route compareCode ⟨1,cmp h b k n r⟩ (borrowTime b.length)
      ⟨7,cmp h [] (b.length+k) n r⟩) ∨
    (∃ y, val b = val y+1 ∧ y.length = b.length ∧
      Route compareCode ⟨1,cmp h b k n r⟩ (borrowTime b.length) ⟨4,cmp h y k n r⟩) := by
  have l : At compareCode 1 (.take 5 7 2 3) := rfl
  induction b generalizing k with
  | nil =>
    rw [List.length_nil,Nat.zero_add k]
    exact Or.inl ⟨rfl,(pull5 l _ _ _ _ [] [] _).weaken (by decide)⟩
  | cons x b ih =>
    have a := pull5 l h.x h.y h.tape h.level [] (x::b) (ones k::[]::[]::[]::tally n::r)
    have e : borrowTime (x::b).length = 2+borrowTime b.length+2 := by
      rw [borrowTime,List.length_cons,Nat.mul_succ,borrowTime,Nat.add_comm 2]
    rw [e]
    cases x with
    | true =>
      refine Or.inr ⟨false::b,?_,rfl,?_⟩
      · rw [valCons,valCons,show bit true = 1 from rfl,show bit false = 0 from rfl,
          Nat.zero_add,Nat.add_comm 1]
      · exact (a.join (push5 (show At compareCode 3 (.put 5 false 4) from rfl) _ _ _ _ _ _ _)).weaken
          (Nat.le_add_left _ _)
    | false =>
      have t := a.join (push6 (show At compareCode 2 (.put 6 true 1) from rfl) _ _ _ _ _ _ _ _)
      cases ih (k+1) with
      | inl v =>
        refine Or.inl ⟨?_,?_⟩
        · rw [valCons,v.left]; rfl
        · rw [List.length_cons,Nat.succ_add b.length k]
          exact (t.join v.right).weaken (Nat.le_add_right _ _)
      | inr v =>
        cases v with
        | intro y u =>
          refine Or.inr ⟨true::y,?_,congrArg Nat.succ u.right.left,?_⟩
          · rw [valCons,valCons,u.left,Nat.mul_succ,show bit false = 0 from rfl,
              show bit true = 1 from rfl,Nat.zero_add,Nat.add_comm 1]
          · exact (t.join u.right.right).join (unroll h y k n r)
#print axioms unroll
#print axioms borrow
end SatReview.Gen.Hist.VM.Selector

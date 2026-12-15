import DirectHit
namespace SatReview.Gen.Hist.VM.Direct
open Names Iso Aff Selector
-- A borrow uses stack 0. Pop consecutive low zeros into a tally of
-- pending ones. Underflow consumes the last (all-zero) assignment.
def pending (x y b j w : Bits) (k : Nat) (r : Bank) :=
  ones k::[]::[]::[]::[]::saved (rev x []) (rev y []) (rev b []) (rev j []) w r

variable (x y b j : Bits) (r : Bank)

theorem unborrow (w : Bits) (k : Nat) :
    Route code ⟨45,pending x y b j w (k+1) r⟩ 2
      ⟨45,pending x y b j (true::w) k r⟩ := by
  have t := take0 tag45 (ones (k+1))
    ([]::[]::[]::[]::saved (rev x []) (rev y []) (rev b []) (rev j []) w r)
  exact t.join (push9 tag46 _ _ _ _ _ _ _ _ _ _ _)

theorem subtractOne (w : Bits) (k : Nat) :
    (val w = 0 ∧ Route code ⟨42,pending x y b j w k r⟩ (borrowTime w.length)
      ⟨47,pending x y b j [] (w.length+k) r⟩) ∨
    (∃ z, val w = val z+1 ∧ z.length = w.length ∧
      Route code ⟨42,pending x y b j w k r⟩ (borrowTime w.length)
        ⟨45,pending x y b j z k r⟩) := by
  induction w generalizing k with
  | nil =>
    rw [List.length_nil,Nat.zero_add k]
    exact Or.inl ⟨rfl,(pull9 tag42 _ _ _ _ _ _ _ _ _ [] _).weaken (by decide)⟩
  | cons v w ih =>
    have a := pull9 tag42 (ones k) [] [] [] [] (rev x []) (rev y []) (rev b [])
      (rev j []) (v::w) ([]::r)
    have e : borrowTime (v::w).length = 2+borrowTime w.length+2 := by
      rw [borrowTime,List.length_cons,Nat.mul_succ,borrowTime,Nat.add_comm 2]
    rw [e]
    cases v with
    | true =>
      refine Or.inr ⟨false::w,?_,rfl,?_⟩
      · rw [valCons,valCons,show bit true = 1 from rfl,show bit false = 0 from rfl,
          Nat.zero_add,Nat.add_comm 1]
      · exact (a.join (push9 tag44 _ _ _ _ _ _ _ _ _ _ _)).weaken (Nat.le_add_left _ _)
    | false =>
      have t := a.join (put0 tag43 (ones k) _)
      cases ih (k+1) with
      | inl u =>
        refine Or.inl ⟨?_,?_⟩
        · rw [valCons,u.left]; rfl
        · rw [List.length_cons,Nat.succ_add w.length k]
          exact (t.join u.right).weaken (Nat.le_add_right _ _)
      | inr u =>
        cases u with
        | intro z h =>
          refine Or.inr ⟨true::z,?_,congrArg Nat.succ h.right.left,?_⟩
          · rw [valCons,valCons,h.left,Nat.mul_succ,show bit false = 0 from rfl,
              show bit true = 1 from rfl,Nat.zero_add,Nat.add_comm 1]
          · exact (t.join h.right.right).join (unborrow x y b j r z k)
#print axioms unborrow
#print axioms subtractOne
end SatReview.Gen.Hist.VM.Direct

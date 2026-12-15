import SelectAdder
namespace SatReview.Gen.Hist.VM.Selector
open Names Iso Aff
variable (h : Head) (a b u v : Bits) (r : Bank)

theorem addWalk (c : Bool) (k : Nat) (s : a.length ≤ k) (t : b.length ≤ k) :
    Route addCode ⟨bit c,regs h a b u v r⟩ (4*k+3)
      ⟨8,regs h [] [] (rev a u) (rev (added a b c) v) r⟩ := by
  induction a,b using pairedInduct generalizing k u v c with
  | empty => exact (haltAdd h u v r c).weaken (Nat.le_add_left _ _)
  | left x xs ih =>
    cases k with
    | zero => cases s
    | succ k =>
      rw [Nat.mul_succ,Nat.add_comm (4*k),Nat.add_assoc]
      exact (addLeft h xs [] u v r x c).join
        (ih _ _ _ k (Nat.le_of_succ_le_succ s) (Nat.zero_le _))
  | right y ys ih =>
    cases k with
    | zero => cases t
    | succ k =>
      rw [Nat.mul_succ,Nat.add_comm (4*k),Nat.add_assoc]
      exact ((addRight h ys u v r y c).weaken (show 3 ≤ 4 by decide)).join
        (ih _ _ _ k (Nat.zero_le _) (Nat.le_of_succ_le_succ t))
  | both x xs y ys ih =>
    cases k with
    | zero => cases s
    | succ k =>
      rw [Nat.mul_succ,Nat.add_comm (4*k),Nat.add_assoc]
      exact (addLeft h xs (y::ys) u v r x c).join
        (ih _ _ _ k (Nat.le_of_succ_le_succ s) (Nat.le_of_succ_le_succ t))

theorem restoreA :
    Route addCode ⟨8,regs h a [] u v r⟩ (2*u.length+1)
      ⟨28,regs h (rev u a) [] [] v r⟩ := by
  have l : At addCode 8 (.take 6 28 26 27) := rfl
  induction u generalizing a with
  | nil => exact pull6 l _ _ _ _ a [] [] _
  | cons x u ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm (2*u.length),Nat.add_assoc]
    have t := pull6 l h.x h.y h.tape h.level a [] (x::u) (v::r)
    cases x with
    | false => exact (t.join (push4 (show At addCode 26 (.put 4 false 8) from rfl) _ _ _ _ _ _)).join (ih _)
    | true => exact (t.join (push4 (show At addCode 27 (.put 4 true 8) from rfl) _ _ _ _ _ _)).join (ih _)

theorem restoreB :
    Route addCode ⟨28,regs h a b [] v r⟩ (2*v.length+1)
      ⟨31,regs h a (rev v b) [] [] r⟩ := by
  have l : At addCode 28 (.take 7 31 29 30) := rfl
  induction v generalizing b with
  | nil => exact pull7 l _ _ _ _ a b [] [] _
  | cons x v ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm (2*v.length),Nat.add_assoc]
    have t := pull7 l h.x h.y h.tape h.level a b [] (x::v) r
    cases x with
    | false => exact (t.join (push5 (show At addCode 29 (.put 5 false 28) from rfl) _ _ _ _ _ _ _)).join (ih _)
    | true => exact (t.join (push5 (show At addCode 30 (.put 5 true 28) from rfl) _ _ _ _ _ _ _)).join (ih _)

def addTime (k : Nat) := 4*k+3+(2*k+1)+(2*(k+1)+1)

theorem adderRun (k : Nat) (s : a.length ≤ k) (t : b.length ≤ k) :
    Runs addCode (regs h a b [] [] r) (addTime k) (regs h a (added a b false) [] [] r) := by
  let z := added a b false
  have x := restoreA h [] (rev a []) (rev z []) r
  have y := restoreB h a [] (rev z []) r
  rw [revLen,List.length_nil,Nat.add_zero,undo] at x y
  have l := Nat.succ_le_succ (Nat.mul_le_mul_left 2 s)
  have g := Nat.succ_le_succ (Nat.mul_le_mul_left 2 (sumSize s t false))
  exact (((addWalk h a b [] [] r false k s t).join x).join y).weaken
    (Nat.add_le_add (Nat.add_le_add_left l _) g)
#print axioms addWalk
#print axioms restoreA
#print axioms restoreB
#print axioms adderRun
end SatReview.Gen.Hist.VM.Selector

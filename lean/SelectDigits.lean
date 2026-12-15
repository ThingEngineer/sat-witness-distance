import SelectBinary
namespace SatReview.Gen.Hist.VM.Selector
open Names Iso Aff
theorem emptySum {a b : Bits} {c : Bool} (h : added a b c = []) :
    a = [] ∧ b = [] ∧ c = false := by
  cases a with
  | nil =>
    cases b with
    | nil =>
      cases c with
      | false => exact ⟨rfl,rfl,rfl⟩
      | true => cases h
    | cons => cases h
  | cons _ _ => cases b <;> cases h

theorem cleanStep {x y c : Bool} {a b : Bits} (t : tidy (added a b (carry x y c)))
    (s : a = [] → b = [] → x = true ∨ y = true) :
    tidy (sumBit x y c :: added a b (carry x y c)) := by
  refine ⟨t,?_⟩
  intro e
  have l := emptySum e
  have u := s l.left l.right.left
  have f := l.right.right
  cases x <;> cases y <;> cases c <;> first | rfl | solve | cases f | cases u <;> contradiction

theorem cleanSum {a b : Bits} (ha : tidy a) (hb : tidy b) (c : Bool) :
    tidy (added a b c) := by
  induction a,b using pairedInduct generalizing c with
  | empty =>
    cases c with
    | false => exact True.intro
    | true => exact ⟨True.intro,fun _ => rfl⟩
  | left x xs ih =>
    exact cleanStep (x:=x) (y:=false) (c:=c) (ih ha.left hb _)
      (fun h _ => Or.inl (ha.right h))
  | right y ys ih =>
    exact cleanStep (x:=false) (y:=y) (c:=c) (ih ha hb.left _)
      (fun _ h => Or.inr (hb.right h))
  | both x xs y ys ih =>
    exact cleanStep (x:=x) (y:=y) (c:=c) (ih ha.left hb.left _)
      (fun h _ => Or.inl (ha.right h))

theorem sumSize {a b : Bits} {k : Nat} (l : a.length ≤ k) (e : b.length ≤ k) (c : Bool) :
    (added a b c).length ≤ k+1 := by
  induction a,b using pairedInduct generalizing k c with
  | empty =>
    cases c with
    | false => exact Nat.zero_le _
    | true => exact Nat.succ_pos _
  | left x xs ih =>
    cases k with
    | zero => cases l
    | succ k => exact Nat.succ_le_succ (ih (Nat.le_of_succ_le_succ l) (Nat.zero_le _) _)
  | right y ys ih =>
    cases k with
    | zero => cases e
    | succ k => exact Nat.succ_le_succ (ih (Nat.zero_le _) (Nat.le_of_succ_le_succ e) _)
  | both x xs y ys ih =>
    cases k with
    | zero => cases l
    | succ k => exact Nat.succ_le_succ (ih (Nat.le_of_succ_le_succ l) (Nat.le_of_succ_le_succ e) _)
#print axioms emptySum
#print axioms cleanStep
#print axioms cleanSum
#print axioms sumSize
end SatReview.Gen.Hist.VM.Selector

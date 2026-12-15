import TableauCell
namespace SatReview.Gen.Hist.VM.Tableau
open Names Iso
def stem (x : Bits) := unary x.length x
theorem joinStem (x w : Bits) : paired x w = stem x ++ w := by
  have h (n : Nat) : unary n (x++w) = unary n x ++ w := by
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg (List.cons true) ih
  exact h _

def cells (p : Spec) (x : Bits) :=
  (stem x).length + p.limit.bound x.length + p.time.bound x.length

theorem paid (p : Spec) (x : Bits) :
    cells p x ≤ ((maxInput p.limit).add (clockBudget p.time)).clock.bound x.length := by
  unfold cells stem
  rw [unarySize,Nat.add_assoc (x.length+1) x.length]
  exact ((maxInput p.limit).add (clockBudget p.time)).covers _

theorem grows (c : Code) (s : State) (d : Bool) :
    (stack (step c s) d).length ≤ (stack s d).length+1 := by
  have l (xs : Bits) : (xs.drop 1).length ≤ xs.length+1 := by
    cases xs with
    | nil => exact Nat.zero_le _
    | cons => exact Nat.le_trans (Nat.le_succ _) (Nat.le_succ _)
  rw [step]
  cases c.get? s.pc with
  | none => exact Nat.le_succ _
  | some op =>
    cases op with
    | push b => cases b <;> cases d <;> first | exact Nat.le_succ _ | exact Nat.le_refl _
    | pop b => cases b <;> cases d <;> first | exact Nat.le_succ _ | exact l _
    | toss => exact Nat.le_succ _
    | stop => exact Nat.le_succ _

theorem sentinel (p : Spec) (x w : Bits) (h : w.length ≤ p.limit.bound x.length)
    (t : Nat) (u : t ≤ p.time.bound x.length) (d : Bool) :
    (stack (trace p x w t) d).get? (cells p x) = none := by
  apply outside
  have a (k : Nat) : (stack (trace p x w k) d).length ≤ (paired x w).length+k := by
    induction k with
    | zero => cases d with
      | false => exact Nat.le_refl _
      | true => exact Nat.zero_le _
    | succ k ih => exact Nat.le_trans (grows _ (trace p x w k) d) (Nat.succ_le_succ ih)
  have b := a t
  rw [joinStem,lenCat] at b
  exact Nat.le_trans b (Nat.add_le_add (Nat.add_le_add_left h _) u)
#print axioms joinStem
#print axioms paid
#print axioms grows
#print axioms sentinel
end SatReview.Gen.Hist.VM.Tableau

import TableauControl
namespace SatReview.Gen.Hist.VM.Tableau
open Names Iso
inductive Feed where
  | literal (v : Bool)
  | read (i : Nat)

def feed (d : Bool) (i : Nat) : Option Op → Feed
  | some (.push b v _) =>
    if b = d then
      match i with
      | 0 => .literal v
      | j+1 => .read j
    else .read i
  | some (.pop b _ _ _) => if b = d then .read (i+1) else .read i
  | _ => .read i

def lookup (xs : Bits) : Feed → Letter
  | .literal v => some v
  | .read i => xs.get? i

theorem popCell (xs : Bits) (i : Nat) : (xs.drop 1).get? i = xs.get? (i+1) := by
  cases xs with
  | nil => cases i <;> rfl
  | cons => rfl

theorem localStep (c : Code) (s : State) (d : Bool) (i : Nat) :
    (stack (step c s) d).get? i = lookup (stack s d) (feed d i (c.get? (pc c s.pc))) := by
  rw [(address c s.pc).right,step]
  cases c.get? s.pc with
  | none => rfl
  | some op =>
    cases op with
    | push b v j => cases b <;> cases d <;> cases i <;> rfl
    | pop b e z o =>
      cases b <;> cases d <;> first | rfl | exact popCell _ _
    | toss => rfl
    | stop => rfl

theorem radius (d : Bool) (i : Nat) (o : Option Op) (j : Nat)
    (e : feed d i o = .read j) : j ≤ i+1 := by
  have a (k n : Nat) (h : Feed.read k = Feed.read n) : n = k := by cases h; rfl
  cases o with
  | none => rw [a i j e]; exact Nat.le_succ _
  | some op =>
    cases op with
    | push b v k =>
      dsimp only [feed] at e
      cases Decidable.em (b = d) with
      | inl h =>
        rw [if_pos h] at e
        cases i with
        | zero => cases e
        | succ i => rw [a i j e]; exact Nat.le_trans (Nat.le_succ _) (Nat.le_succ _)
      | inr h => rw [if_neg h] at e; rw [a i j e]; exact Nat.le_succ _
    | pop b =>
      dsimp only [feed] at e
      cases Decidable.em (b = d) with
      | inl h => rw [if_pos h] at e; rw [a _ _ e]; exact Nat.le_refl _
      | inr h => rw [if_neg h] at e; rw [a _ _ e]; exact Nat.le_succ _
    | toss => rw [a i j e]; exact Nat.le_succ _
    | stop => rw [a i j e]; exact Nat.le_succ _
#print axioms popCell
#print axioms localStep
#print axioms radius
end SatReview.Gen.Hist.VM.Tableau

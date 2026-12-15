import TableauExact
namespace SatReview.Gen.Hist.VM.Clauses
open Names Iso SatReview.Gen.Hist.VM.Tableau
inductive Key where
  | ctrl (t i : Nat)
  | cell (t : Nat) (d : Bool) (k : Nat) (a : Letter)

inductive Row where
  | pin (x : Key)
  | ban (x : Key)
  | imply (x y : Key)
  | fire (x y z : Key)
  | pick (x y z : Key)

def holds (m : Marks) : Key → Prop
  | .ctrl t i => m.ctrl t i
  | .cell t d k a => m.tape t d k a

def satisfied (m : Marks) : Row → Prop
  | .pin x => holds m x
  | .ban x => ¬ holds m x
  | .imply x y => holds m x → holds m y
  | .fire x y z => holds m x → holds m y → holds m z
  | .pick x y z => holds m x ∨ holds m y ∨ holds m z

abbrev Rows := List Row
def allRows (m : Marks) : Rows → Prop
  | [] => True
  | x::xs => satisfied m x ∧ allRows m xs

def batch (f : Nat → Rows) : Nat → Rows
  | 0 => []
  | n+1 => f n ++ batch f n

variable (m : Marks)
theorem single (x : Row) : allRows m [x] ↔ satisfied m x :=
  ⟨fun h => h.left,fun h => ⟨h,True.intro⟩⟩

theorem cat (a b : Rows) : allRows m (a++b) ↔ allRows m a ∧ allRows m b := by
  induction a with
  | nil => exact ⟨fun h => ⟨True.intro,h⟩,fun h => h.right⟩
  | cons v a ih =>
    exact ⟨fun h => ⟨⟨h.left,(ih.mp h.right).left⟩,(ih.mp h.right).right⟩,
      fun h => ⟨h.left.left,ih.mpr ⟨h.left.right,h.right⟩⟩⟩

theorem every (f : Nat → Rows) (n : Nat) :
    allRows m (batch f n) ↔ ∀ i, i < n → allRows m (f i) := by
  induction n with
  | zero => exact ⟨fun _ i l => False.elim (Nat.not_lt_zero _ l),fun _ => True.intro⟩
  | succ n ih =>
    rw [batch]
    apply Iff.trans (cat m _ _)
    constructor
    · intro h i l
      cases Nat.lt_or_ge i n with
      | inl a => exact ih.mp h.right i a
      | inr a => rw [Nat.le_antisymm (Nat.le_of_succ_le_succ l) a]; exact h.left
    intro h
    exact ⟨h _ (Nat.lt_succ_self _),ih.mpr (fun i a => h i (Nat.lt_trans a (Nat.lt_succ_self _)))⟩
#print axioms single
#print axioms cat
#print axioms every
end SatReview.Gen.Hist.VM.Clauses

import TableauNormalize
namespace SatReview.Gen.Hist.VM.Tableau
open Names Iso
abbrev Letter := Option Bool
def stack (s : State) : Bool → Bits
  | false => s.left
  | true => s.right

def pc (c : Code) (i : Nat) := if i < c.length then i else c.length

theorem outside {α : Type} (l : List α) (i : Nat) (h : l.length ≤ i) : l.get? i = none := by
  induction l generalizing i with
  | nil => cases i <;> rfl
  | cons a l ih =>
    cases i with
    | zero => exact False.elim (Nat.not_succ_le_zero _ h)
    | succ i => exact ih _ (Nat.le_of_succ_le_succ h)

theorem address (c : Code) (i : Nat) : pc c i ≤ c.length ∧ c.get? (pc c i) = c.get? i := by
  unfold pc
  cases Nat.lt_or_ge i c.length with
  | inl l => rw [if_pos l]; exact ⟨Nat.le_of_lt l,rfl⟩
  | inr l =>
    rw [if_neg (fun h => Nat.not_le_of_gt h l)]
    exact ⟨Nat.le_refl _,(outside c _ (Nat.le_refl _)).trans (outside c _ l).symm⟩

def port : Option Op → Bool
  | some (.pop d _ _ _) => d
  | _ => false

def target (c : Code) (i : Nat) (a : Letter) : Option Op → Nat
  | some (.pop _ e z o) => pc c (match a with
      | none => e
      | some false => z
      | some true => o)
  | some (.push _ _ j) => pc c j
  | some (.toss z _) => pc c z
  | _ => i

def top (c : Code) (s : State) := (stack s (port (c.get? s.pc))).get? 0

theorem control (c : Code) (s : State) :
    pc c (step c s).pc =
      target c (pc c s.pc) (top c s) (c.get? (pc c s.pc)) := by
  rw [(address c s.pc).right,step,top]
  cases c.get? s.pc with
  | none => rfl
  | some op =>
    cases op with
    | pop d e z o =>
      cases d with
      | false =>
        unfold port stack nextState
        cases s.left with
        | nil => rfl
        | cons v l => cases v <;> rfl
      | true =>
        unfold port stack nextState
        cases s.right with
        | nil => rfl
        | cons v l => cases v <;> rfl
    | push d b j => cases d <;> rfl
    | toss => rfl
    | stop => rfl
#print axioms outside
#print axioms address
#print axioms control
end SatReview.Gen.Hist.VM.Tableau

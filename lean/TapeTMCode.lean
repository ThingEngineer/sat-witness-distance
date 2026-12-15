import TapeTMModel
namespace SatReview.Gen.Hist.VM.TapeTM
open Names Iso Aff
def loc : Nat → Nat
  | 0 => 0
  | i+1 => (loc i+1)+1

def uniform (d : Bool) (u : Action) : Cmd := .inspect d u u u
def first (p : Nat) : Op → Cmd
  | .stop v => .halt v
  | .push d _ _ => uniform d (.left,p+1)
  | _ => .toss (p+1) (p+1)
def second : Op → Cmd
  | .stop v => .halt v
  | .push d v j => uniform d (.stay (some v),loc j)
  | .pop d e z o => .inspect d (.right none,loc e) (.right none,loc z) (.right none,loc o)
  | .toss z o => .toss (loc z) (loc o)
def emit : Nat → Code → Table
  | _,[] => []
  | p,a::t => first p a :: second a :: emit (p+1+1) t

theorem locEq (i : Nat) : loc i = 2*i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [loc,Nat.mul_succ,ih]

theorem pairAt (p : Nat) (c : Code) (i : Nat) :
    match c.get? i with
    | none => (emit p c).get? (loc i) = none
    | some a => (emit p c).get? (loc i) = some (first (p+loc i) a) ∧
        (emit p c).get? (loc i+1) = some (second a) := by
  induction c generalizing p i with
  | nil => cases i <;> rfl
  | cons a c ih =>
    cases i with
    | zero => exact ⟨rfl,rfl⟩
    | succ i =>
      have h : p+loc (i+1) = p+1+1+loc i := by
        rw [loc,Nat.add_assoc p 1 1,Nat.add_assoc p 2,Nat.add_comm 2]
      rw [h]
      exact ih _ _
#print axioms locEq
#print axioms pairAt
end SatReview.Gen.Hist.VM.TapeTM

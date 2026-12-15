import SATMembership
namespace SatReview.Gen.Hist.VM
open Names
-- All jump targets in the component are translated, including back edges.
def relocate (p : Nat) : Ins → Ins
  | .put i v j => .put i v (p+j)
  | .take i e z o => .take i (p+e) (p+z) (p+o)
  | .flip z o => .flip (p+z) (p+o)
  | .halt v => .halt v

def moved (p : Nat) (s : Config) : Config := ⟨p+s.pc,s.data⟩

variable {P Q : Listing} {p i : Nat} {op : Ins} {s u : Config} {n t : Nat} {f : Event}
theorem mappedAt (a : At Q i op) : At (Q.map (relocate p)) i (relocate p op) := by
  induction Q generalizing i with
  | nil => cases i <;> cases a
  | cons x xs ih =>
    cases i with
    | zero =>
      have e : some x = some op := a
      cases e
      rfl
    | succ j => exact ih a

def Includes (P : Listing) (p : Nat) (Q : Listing) := Placed P p (Q.map (relocate p))

theorem shiftAt (l : Includes P p Q) (a : At Q i op) : At P (p+i) (relocate p op) :=
  l _ _ (mappedAt a)

theorem shiftStep (l : Includes P p Q) (a : Step Q s u) : Step P (moved p s) (moved p u) := by
  cases a with
  | put xs x ys h => exact Step.put xs x ys (shiftAt l h)
  | take xs x ys h =>
    cases x with
    | nil => exact Step.take xs [] ys (shiftAt l h)
    | cons b x => cases b <;> exact Step.take xs (_::x) ys (shiftAt l h)

theorem shiftRoute (l : Includes P p Q) (r : Route Q s n u) :
    Route P (moved p s) n (moved p u) := by
  induction r with
  | stay => exact Route.stay _
  | one h => exact Route.one (shiftStep l h)
  | join _ _ a b => exact a.join b
  | weaken _ e a => exact a.weaken e

theorem shiftSolves (l : Includes P p Q) (r : Solves Q s n t f) :
    Solves P (moved p s) n t f := by
  induction r with
  | halt a b => exact Solves.halt (shiftAt l a) b
  | lead r _ ih => exact Solves.lead (shiftRoute l r) ih
  | branch h _ ih =>
    apply Solves.branch (shiftAt l h)
    intro v
    have a := ih v
    cases v <;> exact a
  | weaken _ e ih => exact ih.weaken e
#print axioms mappedAt
#print axioms shiftAt
#print axioms shiftStep
#print axioms shiftRoute
#print axioms shiftSolves
end SatReview.Gen.Hist.VM

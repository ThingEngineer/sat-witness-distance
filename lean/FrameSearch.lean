import BilinearBand
namespace SatReview.Gen.Hist
open Names
def FixedCriterion (D : Nat) (gap : Input → Nat) (r : Radius) (base : Input) :=
  ∀ a q, Reach (driver (cutoffLoss gap)) a base q → q.maps.length < cap (D^10) base →
    threshold q ≤ q.limit →
      (∃ s, slackEnough r (owners q).length s ∧ s + errorCap q ≤ gap q) ∧
      ∃ x y C, TensorSetup q x y D (gap q) ∧ blockFrames C x ∧ blockFrames C y ∧
        C^x.length*C^y.length ≤ D^2

theorem fixedTensor {base : Input} {r : Radius} {D : Nat} {gap : Input → Nat}
    (p : FixedCriterion D gap r base) : TensorCriterion D gap r base := by
  intro a q reach short ask
  have h := p a q reach short ask
  refine ⟨h.left,?_⟩
  cases h.right with
  | intro x v => cases v with
    | intro y w => cases w with
      | intro C u =>
        exact ⟨x,y,u.left,blocksToEstimates u.right.left u.right.right.left u.right.right.right⟩

theorem fixedSearch {base : Input} {g : CNF base.n} {r : Radius} {D : Nat} {gap : Input → Nat}
    (l : Legal base g) (o : LayoutOK base) (start : base.maps = []) (pos : 0 < D^10)
    (p : FixedCriterion D gap r base) (m : Program) (ok : correctOn m r) :
    (finalState (D^10) (driver (cutoffLoss gap)) (answersOf m) base).maps.length < cap (D^10) base ∧
    (finalState (D^10) (driver (cutoffLoss gap)) (answersOf m) base).limit < threshold base ∧
    ((∃ w, solve (D^10) (driver (cutoffLoss gap)) (answersOf m) base g = some w) ↔ Has g) :=
  tensorSearch l o start pos (fixedTensor p) m ok

#print axioms fixedTensor
#print axioms fixedSearch
end SatReview.Gen.Hist

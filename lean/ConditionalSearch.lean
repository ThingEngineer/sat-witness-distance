import PaperRate
namespace SatReview.Gen.Hist
open Names
def PaperCriterion (D : Nat) (gap : Input → Nat) (r : Radius) (base : Input) :=
  ∀ a q, Reach (driver (cutoffLoss gap)) a base q → q.maps.length < cap (D^10) base →
    threshold q ≤ q.limit →
      (∃ s, slackEnough r (owners q).length s ∧ s + errorCap q ≤ gap q) ∧
      ∀ z, ∃ m n d W, 0 < m ∧ 0 < n ∧ 2^(q.r-1) = m*n ∧
        PaperBounds D d W (gap q) (fun j => cachedLoss q z (2*j))
          (rectangle (m*n) n) ((m*n)*(m*n))

theorem paperGrid {D : Nat} {r : Radius} {base : Input} {gap : Input → Nat}
    (p : PaperCriterion D gap r base) : GridCriterion (D^10) gap r base := by
  intro a q reach short ask
  have u := p a q reach short ask
  refine ⟨u.left,?_⟩
  intro z
  cases u.right z with
  | intro m e => cases e with
    | intro n e => cases e with
      | intro d e => cases e with
        | intro W h =>
          have pos := Nat.mul_pos h.left h.right.left
          cases coefficients (owners q).length (Nat.mul_pos pos pos) h.right.right.right with
          | intro A e => cases e with
            | intro C e => cases e with
              | intro L t => exact ⟨m,n,A,C,L,h.left,h.right.left,h.right.right.left,t⟩

theorem conditionalSearch {base : Input} {g : CNF base.n} {r : Radius} {D : Nat} {gap : Input → Nat}
    (l : Legal base g) (o : LayoutOK base) (start : base.maps = []) (pos : 0 < D^10)
    (p : PaperCriterion D gap r base) (m : Program) (ok : correctOn m r) :
    (finalState (D^10) (driver (cutoffLoss gap)) (answersOf m) base).maps.length < cap (D^10) base ∧
    (finalState (D^10) (driver (cutoffLoss gap)) (answersOf m) base).limit < threshold base ∧
    ((∃ w, solve (D^10) (driver (cutoffLoss gap)) (answersOf m) base g = some w) ↔ Has g) :=
  gridReduction l o start pos (paperGrid p) m ok

theorem checkerBounds : PaperBounds 32 1 1 0 checker (rectangle 4 2) 16 :=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide⟩

theorem checkerPaper : 2*4 ≤ 32^10 * farCount 1 0 checker 0 4 :=
  paperRate (m:=2) (n:=2) (by decide) (by decide) checkerBounds

#print axioms paperGrid
#print axioms conditionalSearch
#print axioms checkerBounds
#print axioms checkerPaper
end SatReview.Gen.Hist

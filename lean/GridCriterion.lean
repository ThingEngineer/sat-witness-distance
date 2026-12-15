import Rectangle
namespace SatReview.Gen.Hist
open Names
def GridEvidence (B : Nat) (gap : Input → Nat) (d : Input) (z : Word (owners d).length) :=
  ∃ m n A C L : Nat, 0 < m ∧ 0 < n ∧ 2^(d.r-1) = m*n ∧
    8*square C ≤ B*L ∧
    Moments (owners d).length (gap d) A C L (fun j => cachedLoss d z (2*j))
      (rectangle (m*n) n) ((m*n)*(m*n))

theorem gridRate {d : Input} {B : Nat} {gap : Input → Nat} {z : Word (owners d).length}
    (o : LayoutOK d) (e : GridEvidence B gap d z) : 2^d.r ≤ B * extremes gap d z := by
  cases e with
  | intro m e => cases e with
    | intro n e => cases e with
      | intro A e => cases e with
        | intro C e => cases e with
          | intro L h =>
            unfold extremes
            rw [periodSize o,h.right.right.left]
            exact momentRate (rectBalance m n h.left h.right.left) h.right.right.right.right
              h.right.right.right.left

def GridCriterion (B : Nat) (gap : Input → Nat) (r : Radius) (base : Input) :=
  ∀ a d, Reach (driver (cutoffLoss gap)) a base d → d.maps.length < cap B base →
    threshold d ≤ d.limit →
      (∃ s, slackEnough r (owners d).length s ∧ s + errorCap d ≤ gap d) ∧
      ∀ z, GridEvidence B gap d z

theorem gridReduction {base : Input} {g : CNF base.n} {r : Radius} {B : Nat} {gap : Input → Nat}
    (l : Legal base g) (o : LayoutOK base) (start : base.maps = []) (pos : 0 < B)
    (h : GridCriterion B gap r base) (m : Program) (ok : correctOn m r) :
    (finalState B (driver (cutoffLoss gap)) (answersOf m) base).maps.length < cap B base ∧
    (finalState B (driver (cutoffLoss gap)) (answersOf m) base).limit < threshold base ∧
    ((∃ w, solve B (driver (cutoffLoss gap)) (answersOf m) base g = some w) ↔ Has g) := by
  apply tailReduction l o start pos _ m ok
  intro a d reach short ask
  have e := h a d reach short ask
  exact ⟨e.left,fun z => gridRate (reachLayout o reach) (e.right z)⟩

#print axioms gridRate
#print axioms gridReduction
end SatReview.Gen.Hist

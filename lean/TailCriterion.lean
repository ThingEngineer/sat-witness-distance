import OneAnchor
namespace SatReview.Gen.Hist
open Names
variable {base : Input} {g : CNF base.n} {r : Radius} {B : Nat} {gap : Input → Nat}

def TailCriterion (B : Nat) (gap : Input → Nat) (r : Radius) (base : Input) :=
  ∀ a d, Reach (driver (cutoffLoss gap)) a base d → d.maps.length < cap B base →
    threshold d ≤ d.limit →
      (∃ s, slackEnough r (owners d).length s ∧ s + errorCap d ≤ gap d) ∧
      ∀ z, 2^d.r ≤ B * extremes gap d z

theorem tailSufficient (o : LayoutOK base) (h : TailCriterion B gap r base) :
    Sufficient B (cutoffLoss gap) r base := by
  intro a d reach short ask z
  have lay := reachLayout o reach
  have est := h a d reach short ask
  have above : (owners d).length ≤ cutoffLoss gap d := Nat.le_add_right _ _
  refine ⟨⟨Nat.lt_of_lt_of_le (powPos _) (retainedHalf lay above z),?_⟩,?_⟩
  · rw [exactDeleted lay]
    exact est.right z
  · cases est.left with
    | intro s hs =>
      refine ⟨s,hs.left,?_⟩
      rw [Nat.add_assoc]
      exact Nat.add_le_add_left hs.right _

theorem tailReduction (l : Legal base g) (o : LayoutOK base)
    (start : base.maps = []) (pos : 0 < B) (h : TailCriterion B gap r base)
    (m : Program) (ok : correctOn m r) :
    (finalState B (driver (cutoffLoss gap)) (answersOf m) base).maps.length < cap B base ∧
    (finalState B (driver (cutoffLoss gap)) (answersOf m) base).limit < threshold base ∧
    ((∃ w, solve B (driver (cutoffLoss gap)) (answersOf m) base g = some w) ↔ Has g) :=
  concreteReduction l o start pos (tailSufficient o h) m ok

#print axioms tailSufficient
#print axioms tailReduction
end SatReview.Gen.Hist

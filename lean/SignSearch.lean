import SignEstimates
namespace SatReview.Gen.Hist
open Names
structure SignLayout (q : Input) (x y : Axis) (m d D g : Nat) : Prop where
  valid : LayoutOK q
  pair : q.axes = [(x,y)]
  high : 0 < m
  period : 2^(q.r-1) = m*2^bitsUsed x
  centered : FairAxes q x y (m*2^bitsUsed x)
  cols : (firstAxis q x).value.length = d
  rows : (secondAxis q x y).value.length = d
  large : 512 ≤ D^2
  dimension : 0 < d
  slack : 2*((2*D^2)*four g) ≤ d

def HasEstimates (q : Input) (x y : Axis) (m D : Nat) :=
  ∀ z, SignEstimates D (tileNorm q x y z) (totalMass q x y)
    (m*2^bitsUsed x) (negative q x y z)

theorem actualBounds {q : Input} {x y : Axis} {m d D g : Nat}
    (l : SignLayout q x y m d D g) (s : HasEstimates q x y m D)
    (z : Word (owners q).length) :
    let P := m*2^bitsUsed x
    PaperBounds D d (tileNorm q x y z) g (fun t => cachedLoss q z (2*t))
      (rectangle P (2^bitsUsed x)) (P*P) :=
  transferBounds (rectBalance _ _ l.high (powPos _))
    (actualCenter l.valid l.pair z l.high l.centered) (s z)
    (bilinearMixed l.valid l.pair z _) l.large l.dimension
    (normSquare l.valid l.pair z l.cols l.rows) l.slack

def SignCriterion (D : Nat) (gap : Input → Nat) (r : Radius) (base : Input) :=
  ∀ a q, Reach (driver (cutoffLoss gap)) a base q → q.maps.length < cap (D^10) base →
    threshold q ≤ q.limit →
      (∃ s, slackEnough r (owners q).length s ∧ s + errorCap q ≤ gap q) ∧
      ∃ x y m d, SignLayout q x y m d D (gap q) ∧ HasEstimates q x y m D

theorem signPaper {base : Input} {r : Radius} {D : Nat} {gap : Input → Nat}
    (p : SignCriterion D gap r base) : PaperCriterion D gap r base := by
  intro a q reach short ask
  have h := p a q reach short ask
  refine ⟨h.left,?_⟩
  intro z
  cases h.right with
  | intro x t => cases t with
    | intro y t => cases t with
      | intro m t => cases t with
        | intro d u =>
          exact ⟨m,2^bitsUsed x,d,tileNorm q x y z,u.left.high,powPos _,u.left.period,
            actualBounds u.left u.right z⟩

theorem signSearch {base : Input} {g : CNF base.n} {r : Radius} {D : Nat} {gap : Input → Nat}
    (l : Legal base g) (o : LayoutOK base) (start : base.maps = []) (pos : 0 < D^10)
    (p : SignCriterion D gap r base) (m : Program) (ok : correctOn m r) :
    (finalState (D^10) (driver (cutoffLoss gap)) (answersOf m) base).maps.length < cap (D^10) base ∧
    (finalState (D^10) (driver (cutoffLoss gap)) (answersOf m) base).limit < threshold base ∧
    ((∃ w, solve (D^10) (driver (cutoffLoss gap)) (answersOf m) base g = some w) ↔ Has g) :=
  conditionalSearch l o start pos (signPaper p) m ok

#print axioms actualBounds
#print axioms signPaper
#print axioms signSearch
end SatReview.Gen.Hist

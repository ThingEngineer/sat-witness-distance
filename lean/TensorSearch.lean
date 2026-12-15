import TensorForm
namespace SatReview.Gen.Hist
open Names
structure TensorSetup (q : Input) (x y : Axis) (D g : Nat) : Prop where
  valid : LayoutOK q
  pair : q.axes = [(x,y)]
  bits : q.r-1 = bitsUsed x + bitsUsed y
  balancedX : centeredHead x
  balancedY : centeredHead y
  dimension : 0 < tensorWidth x
  equal : tensorWidth y = tensorWidth x
  large : 512 ≤ D^2
  slack : 2*((2*D^2)*four g) ≤ tensorWidth x

theorem setupLayout {q : Input} {x y : Axis} {D g : Nat} (u : TensorSetup q x y D g) :
    SignLayout q x y (2^bitsUsed y) (tensorWidth x) D g := by
  refine ⟨u.valid,u.pair,powPos _,?_,fairAxesOfHeads u.valid u.pair u.balancedX u.balancedY,
    (colRep u.valid u.pair 0).left,(rowRep u.valid u.pair 0).left.trans u.equal,
    u.large,u.dimension,u.slack⟩
  rw [u.bits,powJoin,Nat.mul_comm]

def TensorCriterion (D : Nat) (gap : Input → Nat) (r : Radius) (base : Input) :=
  ∀ a q, Reach (driver (cutoffLoss gap)) a base q → q.maps.length < cap (D^10) base →
    threshold q ≤ q.limit →
      (∃ s, slackEnough r (owners q).length s ∧ s + errorCap q ≤ gap q) ∧
      ∃ x y, TensorSetup q x y D (gap q) ∧ tensorEstimates D x y

theorem tensorSigns {base : Input} {r : Radius} {D : Nat} {gap : Input → Nat}
    (p : TensorCriterion D gap r base) : SignCriterion D gap r base := by
  intro a q reach short ask
  have h := p a q reach short ask
  refine ⟨h.left,?_⟩
  cases h.right with
  | intro x v => cases v with
    | intro y w =>
      exact ⟨x,y,_,_,setupLayout w.left,tensorToSigns w.left.valid w.left.pair w.right⟩

theorem tensorSearch {base : Input} {g : CNF base.n} {r : Radius} {D : Nat} {gap : Input → Nat}
    (l : Legal base g) (o : LayoutOK base) (start : base.maps = []) (pos : 0 < D^10)
    (p : TensorCriterion D gap r base) (m : Program) (ok : correctOn m r) :
    (finalState (D^10) (driver (cutoffLoss gap)) (answersOf m) base).maps.length < cap (D^10) base ∧
    (finalState (D^10) (driver (cutoffLoss gap)) (answersOf m) base).limit < threshold base ∧
    ((∃ w, solve (D^10) (driver (cutoffLoss gap)) (answersOf m) base g = some w) ↔ Has g) :=
  signSearch l o start pos (tensorSigns p) m ok

#print axioms setupLayout
#print axioms tensorSigns
#print axioms tensorSearch
end SatReview.Gen.Hist

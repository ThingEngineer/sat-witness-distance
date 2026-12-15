import OppositeRows
namespace SatReview.Gen.Hist
open Names
def testedAxis (x : Axis) :=
  x.isEmpty = false ∧ Every (fun b : Block => b.rows.length = 2^b.width ∧ testedBlock b) x

theorem axisTests {x : Axis} (h : testedAxis x) :
    centeredHead x ∧ completeAxis x ∧ blockFrames 100 x := by
  have v := h.right
  refine ⟨?_,everyMove v (fun _ u => u.left),everyMove v (fun _ u => (certifiedBlock u.right).left)⟩
  cases x with
  | nil => exact False.elim (Bool.noConfusion h.left)
  | cons b bs => exact (certifiedBlock v.left.right).right

structure TestedSetup (q : Input) (x y : Axis) (D g : Nat) : Prop where
  pair : q.axes = [(x,y)]
  fits : q.r ≤ q.n
  width : q.r = 1+(bitsUsed x+bitsUsed y)
  testedX : testedAxis x
  testedY : testedAxis y
  dimension : 0 < tensorWidth x
  equal : tensorWidth y = tensorWidth x
  large : 512 ≤ D^2
  slack : 2*((2*D^2)*four g) ≤ tensorWidth x
  scale : 100^x.length*100^y.length ≤ D^2

theorem fromTests {q : Input} {x y : Axis} {D g : Nat} (h : TestedSetup q x y D g) :
    TensorSetup q x y D g ∧ tensorEstimates D x y := by
  have a := axisTests h.testedX
  have b := axisTests h.testedY
  have e : q.r-1 = bitsUsed x + bitsUsed y := by
    rw [h.width,Rank.subtractPrefix]
  have v : LayoutOK q := by
    refine ⟨?_,?_,h.fits⟩
    · rw [h.pair]
      exact ⟨⟨⟨a.right.left,b.right.left⟩,True.intro⟩,Nat.le_of_eq e.symm⟩
    · rw [h.width,Nat.add_comm]
      exact Nat.zero_lt_succ _
  exact ⟨⟨v,h.pair,e,a.left,b.left,h.dimension,h.equal,h.large,h.slack⟩,
    blocksToEstimates a.right.right b.right.right h.scale⟩

def TestedCriterion (D : Nat) (gap : Input → Nat) (r : Radius) (base : Input) :=
  ∀ a q, Reach (driver (cutoffLoss gap)) a base q → q.maps.length < cap (D^10) base →
    threshold q ≤ q.limit →
      (∃ s, slackEnough r (owners q).length s ∧ s + errorCap q ≤ gap q) ∧
      ∃ x y, TestedSetup q x y D (gap q)

theorem testedTensor {base : Input} {r : Radius} {D : Nat} {gap : Input → Nat}
    (p : TestedCriterion D gap r base) : TensorCriterion D gap r base := by
  intro a q reach short ask
  have h := p a q reach short ask
  refine ⟨h.left,?_⟩
  cases h.right with
  | intro x v => cases v with
    | intro y w => exact ⟨x,y,fromTests w⟩

theorem netSearch {base : Input} {g : CNF base.n} {r : Radius} {D : Nat} {gap : Input → Nat}
    (l : Legal base g) (o : LayoutOK base) (start : base.maps = []) (pos : 0 < D^10)
    (p : TestedCriterion D gap r base) (m : Program) (ok : correctOn m r) :
    (finalState (D^10) (driver (cutoffLoss gap)) (answersOf m) base).maps.length < cap (D^10) base ∧
    (finalState (D^10) (driver (cutoffLoss gap)) (answersOf m) base).limit < threshold base ∧
    ((∃ w, solve (D^10) (driver (cutoffLoss gap)) (answersOf m) base g = some w) ↔ Has g) :=
  tensorSearch l o start pos (testedTensor p) m ok

#print axioms axisTests
#print axioms fromTests
#print axioms testedTensor
#print axioms netSearch
end SatReview.Gen.Hist

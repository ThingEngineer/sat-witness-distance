import ClassQuery
namespace SatReview.Gen.Hist
open Names
variable {n s L : Nat} {g : CNF n} {b : Block} {α : Exponent}
def classOracle (m : Program) : Approx := fun t f => output m (putCNF (keepLast f) []) [] t
def classAnswer (m : Program) := answer (classOracle m)

def classCorrect (m : Program) (r : Radius) :=
  ∀ t f, restricted3 t f → Has f → Close r f (output m (putCNF f []) [] t)

theorem classConditions {B : Nat} {bar : Input → Nat} {r : Radius} {base : Input}
    (o : LayoutOK base) (est : Sufficient B bar r base) (m : Program)
    (ok : classCorrect m r) : Conditions B cachedLoss bar r (classOracle m) base := by
  intro d h short ask
  have q := est (classAnswer m) d h short ask (classAnswer m d)
  refine ⟨q.mass,fun t _ => cachedCorrect (reachLayout o h) _ t,q.gap,?_⟩
  intro p
  exact (sameClose _ _ _).mp (ok _ _ (restrictedQuery d) ((sameHas _).mpr p))

theorem fromTested {D : Nat} {gap : Input → Nat} {r : Radius} {base : Input}
    (o : LayoutOK base) (p : TestedCriterion D gap r base) :
    Sufficient (D^10) (cutoffLoss gap) r base := by
  apply tailSufficient o
  intro a d reach short ask
  have e := paperGrid (signPaper (tensorSigns (testedTensor p))) a d reach short ask
  exact ⟨e.left,fun z => gridRate (reachLayout o reach) (e.right z)⟩

def classSolve (s L : Nat) (b : Block) (g : CNF n) (m : Program) :=
  solve ((scaleFor s g)^10) (driver (cutoffLoss (wideGap (scaleFor s g) L)))
    (classAnswer m) (initialWide s b g) (expanded g (parameters s b g))

def classRecover (s L : Nat) (b : Block) (g : CNF n) (m : Program) : Option (Word n) :=
  match classSolve s L b g m with
  | none => none
  | some w => some (trimWord n w)

theorem classSound {m : Program} {v : Word n}
    (h : classRecover s L b g m = some v) : Sat g v := by
  unfold classRecover at h
  cases e : classSolve s L b g m with
  | none => rw [e] at h; cases h
  | some w =>
    rw [e] at h
    cases h
    exact trimSat (solveSound _ _ _ (initialWide s b g) (expanded g (parameters s b g)) _ e)

theorem classComplete (r : SizedBlock b s L) (p : 20 ≤ s) (l : L ≤ s)
    (lp : 18 ≤ L) (f : exponentFits α L) (width : Width g)
    (m : Program) (ok : classCorrect m (Beyond α)) :
    (∃ v, classRecover s L b g m = some v) ↔ Has g := by
  constructor
  · intro h
    cases h with
    | intro w e => exact ⟨_,classSound e⟩
  · intro yes
    have u := prepared r p l g
    have hp : 0 < heightFor s g := Nat.zero_lt_succ _
    have o := readyLayout u (repeatTest r hp)
    have t := wideTest r hp p lp f u (actualSize r hp p lp u)
    have a := classConditions o (fromTested o t) m ok
    have z := oracleReduction (base := initialWide s b g)
      (g := expanded g (parameters s b g)) (startLegal (padWidth _ width) (fitPad _ _)) o
      rfl (powerPositive (powerPositive (powPos _) _) _) a
    cases z.right.right.mpr ((padHas _ _).mpr yes) with
    | intro w h =>
      have e : classSolve s L b g m = some w := h
      unfold classRecover
      rw [e]
      exact ⟨_,rfl⟩
#print axioms classConditions
#print axioms fromTested
#print axioms classSound
#print axioms classComplete
end SatReview.Gen.Hist

import PickDepth
namespace SatReview.Gen.Hist
open Names
variable {n s L : Nat} {b : Block} {α : Exponent} {g : CNF n}

def parameters (s : Nat) (b : Block) (g : CNF n) := repeated b (heightFor s g)
def scaleFor (s : Nat) (g : CNF n) := (2^s)^(heightFor s g)
def expanded (g : CNF n) (x : Axis) := padSource (enoughPad n x) g
def initialWide (s : Nat) (b : Block) (g : CNF n) :=
  startInput (expanded g (parameters s b g)) (parameters s b g)

def paddedSolve (s L : Nat) (b : Block) (g : CNF n) (m : Program) :=
  solve ((scaleFor s g)^10) (driver (cutoffLoss (wideGap (scaleFor s g) L)))
    (answersOf m) (initialWide s b g) (expanded g (parameters s b g))

def recover (s L : Nat) (b : Block) (g : CNF n) (m : Program) : Option (Word n) :=
  match paddedSolve s L b g m with
  | none => none
  | some w => some (trimWord n w)

theorem recoverSound {m : Program} {v : Word n}
    (h : recover s L b g m = some v) : Sat g v := by
  unfold recover at h
  cases e : paddedSolve s L b g m with
  | none => rw [e] at h; cases h
  | some w =>
    rw [e] at h
    cases h
    exact trimSat (solveSound _ _ _ (initialWide s b g) (expanded g (parameters s b g)) _ e)

theorem scaleLinear (p : 20 ≤ s) (g : CNF n) :
    scaleFor s g ≤ 2^s*2^s*inputSize g :=
  (depthFor (Nat.lt_of_lt_of_le (by decide) p) g).right

theorem allInputs (r : SizedBlock b s L) (p : 20 ≤ s) (l : L ≤ s)
    (lp : 18 ≤ L) (f : exponentFits α L) (width : Width g)
    (m : Program) (ok : correctOn m (Beyond α)) :
    wideResult (scaleFor s g) L (initialWide s b g) (expanded g (parameters s b g)) m := by
  have sp : 0 < s := Nat.lt_of_lt_of_le (by decide) p
  have a : g.length ≤ scaleFor s g :=
    Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (depthFor sp g).left
      (Nat.pow_le_pow_of_le_right (powPos _) (Nat.sub_le _ _)))
  have e : (expanded g (parameters s b g)).length ≤ scaleFor s g :=
    Nat.le_trans (Nat.le_of_eq (mapLen _ _)) a
  exact deterministicBeyond r (Nat.zero_lt_succ _) p lp f (padWidth _ width)
    (fitPad _ _) (wordRoom r p l g) e m ok

theorem recoverComplete (r : SizedBlock b s L) (p : 20 ≤ s) (l : L ≤ s)
    (lp : 18 ≤ L) (f : exponentFits α L) (width : Width g)
    (m : Program) (ok : correctOn m (Beyond α)) :
    (∃ v, recover s L b g m = some v) ↔ Has g := by
  constructor
  · intro h
    cases h with
    | intro w e => exact ⟨_,recoverSound e⟩
  · intro yes
    have u := (allInputs r p l lp f width m ok).right.right.mpr
      ((padHas _ _).mpr yes)
    cases u with
    | intro w h =>
      have e : paddedSolve s L b g m = some w := h
      unfold recover
      rw [e]
      exact ⟨_,rfl⟩

#print axioms recoverSound
#print axioms scaleLinear
#print axioms allInputs
#print axioms recoverComplete
end SatReview.Gen.Hist

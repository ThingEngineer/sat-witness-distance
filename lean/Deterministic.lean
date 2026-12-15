import AllInputs
namespace SatReview.Gen.Hist
open Names
variable {s L n : Nat} {b : Block} {α : Exponent}

structure DeterministicFamily (α : Exponent) (s L : Nat) (b : Block) : Prop where
  frame : SizedBlock b s L
  linearScale : ∀ n (g : CNF n), scaleFor s g ≤ 2^s*2^s*inputSize g
  calls : ∀ n (g : CNF n), cap ((scaleFor s g)^10) (initialWide s b g) ≤ 2*(scaleFor s g)^11
  scan : ∀ n (g : CNF n), threshold (initialWide s b g) ≤ 4*(scaleFor s g)^(L+L+2)
  variables : ∀ n (g : CNF n), sizeFits (initialWide s b g) (scaleFor s g) L
  sound : ∀ n (g : CNF n) m v, recover s L b g m = some v → Sat g v
  complete : ∀ n (g : CNF n), Width g → ∀ m, correctOn m (Beyond α) →
    ((∃ v, recover s L b g m = some v) ↔ Has g) ∧
      wideResult (scaleFor s g) L (initialWide s b g) (expanded g (parameters s b g)) m

theorem prepared (r : SizedBlock b s L) (p : 20 ≤ s) (l : L ≤ s) (g : CNF n) :
    Ready (initialWide s b g) (parameters s b g) (scaleFor s g) := by
  have sp : 0 < s := Nat.lt_of_lt_of_le (by decide) p
  have a : g.length ≤ scaleFor s g :=
    Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (depthFor sp g).left
      (Nat.pow_le_pow_of_le_right (powPos _) (Nat.sub_le _ _)))
  have e : (expanded g (parameters s b g)).length ≤ scaleFor s g :=
    Nat.le_trans (Nat.le_of_eq (mapLen _ _)) a
  exact startReady (fitPad _ _) (wordRoom r p l g) e

theorem makeFamily (r : SizedBlock b s L) (p : 20 ≤ s) (l : L ≤ s)
    (lp : 18 ≤ L) (f : exponentFits α L) : DeterministicFamily α s L b := by
  refine ⟨r,fun _ => scaleLinear p,?_,?_,?_,fun _ _ _ _ h => recoverSound h,?_⟩
  · intro n g
    have e := (prepared r p l g).word
    have q := atPlus (atPower (scaleFor s g) 10) (atPower (scaleFor s g) 10)
    exact atTimes (atUnit (Nat.le_trans (Nat.le_add_right _ 2) e)) q
  · intro n g
    have a := periodScale r (heightFor s g)
    exact atPlus a a
  · intro n g
    exact actualSize r (Nat.zero_lt_succ _) p lp (prepared r p l g)
  · intro n g width m ok
    exact ⟨recoverComplete r p l lp f width m ok,allInputs r p l lp f width m ok⟩

theorem deterministicFamily (α : Exponent) : ∃ s L b, DeterministicFamily α s L b := by
  let L := 18+(16*α.a+4*α.b)
  let s := 20+L
  have p : 20 ≤ s := Nat.le_add_right _ _
  have z : L ≤ s := Nat.le_add_left _ _
  have l : 18 ≤ L := Nat.le_add_right _ _
  have f := chooseExponent α l (Nat.le_add_left _ _)
  cases sizedBlock p z with
  | intro b u => exact ⟨s,L,b,makeFamily u.left p z l f⟩

#print axioms prepared
#print axioms makeFamily
#print axioms deterministicFamily
end SatReview.Gen.Hist

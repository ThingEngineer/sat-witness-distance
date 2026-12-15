import FittedPath
namespace SatReview.Gen.Hist.VM.Fitted
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
structure Plan (α : Exponent) where
  s : Nat
  L : Nat
  b : Gen.Block
  sized : SizedBlock b s L
  rows : Columns.rectangular b
  large : 20 ≤ s
  fit : L ≤ s
  low : 18 ≤ L
  margin : exponentFits α L
theorem available (α : Exponent) : Nonempty (Plan α) := by
  let L := 18+(16*α.a+4*α.b)
  let s := 20+L
  have p : 20 ≤ s := Nat.le_add_right _ _
  have z : L ≤ s := Nat.le_add_left _ _
  have l : 18 ≤ L := Nat.le_add_right _ _
  cases rectangular p z with
  | intro b u => exact ⟨⟨s,L,b,u.left,u.right,p,z,l,chooseExponent α l (Nat.le_add_left _ _)⟩⟩
variable {α : Exponent} {n : Nat} (P : Plan α) (g : CNF n)
def base := initialWide P.s P.b g
def source := expanded g (parameters P.s P.b g)
def height := findDepth (2^P.s) (inputSize g) (inputSize g)
def scaleOf := scaleFor P.s g
def fuel := (scaleOf P g)^10
def bar := cutoffLoss (wideGap (scaleOf P g) P.L)
def policy := driver (bar P g)
theorem layout : LayoutOK (base P g) :=
  readyLayout (Hist.prepared P.sized P.large P.fit g) (repeatTest P.sized (Nat.zero_lt_succ _))
theorem legal (w : Width g) : Legal (base P g) (source P g) :=
  startLegal (padWidth _ w) (fitPad _ _)
theorem sized : sizeFits (base P g) (scaleOf P g) P.L :=
  actualSize P.sized (Nat.zero_lt_succ _) P.large P.low (Hist.prepared P.sized P.large P.fit g)
theorem pace (a : Answers) : Within (fuel P g) (policy P g) a (base P g) := by
  have t := wideTest P.sized (Nat.zero_lt_succ _) P.large P.low P.margin
    (Hist.prepared P.sized P.large P.fit g) (sized P g)
  intro d h short ask
  have m := (fromTested (layout P g) t a d h short ask (a d)).mass
  exact selectedPace ask m.left m.right
#print axioms available
#print axioms layout
#print axioms legal
#print axioms sized
#print axioms pace
end SatReview.Gen.Hist.VM.Fitted

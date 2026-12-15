import DepthCalcProgram
namespace SatReview.Gen.Hist.VM.Dimensions
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
variable {α : Exponent} (P : Fitted.Plan α)
def levels (y : Bits) := findDepth (2^P.s) (Schedule.span y) (Schedule.span y)
def D (y : Bits) := (2^P.s)^(levels P y+1)

theorem pos : 0 < P.s := Nat.lt_of_lt_of_le (by decide : 0 < 20) P.large

def getLevels : Calc (levels P) :=
  (DepthCalc.calcDepth (P.s-1)).cast (by
    intro y
    unfold DepthCalc.result levels
    rw [cancelSub (pos P)])

def getHeight : Calc (fun y => levels P y+1) := (getLevels P).add (Calc.const 1)

theorem ceiling (y : Bits) : D P y ≤ 2^P.s*2^P.s*Schedule.span y := by
  have t := depthBounds (DepthCalc.positive y) (powPos P.s) _
    (depthScale _ _ (pos P))
  unfold D
  rw [Nat.pow_succ,Nat.mul_comm _ (2^P.s),Rank.reassoc]
  exact Nat.mul_le_mul_left _ t.right

def scaleFee : Cost (D P) :=
  ((Cost.fixed (2^P.s*2^P.s)).mul spanCost).less (ceiling P)

def getScale : Calc (D P) :=
  let e := (Calc.const P.s).mul (getHeight P)
  let a : Cost (fun y => 2^(P.s*(levels P y+1))) :=
    (scaleFee P).less (fun y => Nat.le_of_eq (powerRepeat 2 P.s (levels P y+1)).symm)
  (e.exp a).cast (fun y => (powerRepeat 2 P.s (levels P y+1)).symm)
#print axioms pos
#print axioms ceiling
end SatReview.Gen.Hist.VM.Dimensions

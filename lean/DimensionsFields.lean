import DimensionsScale
namespace SatReview.Gen.Hist.VM.Dimensions
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
variable {α : Exponent} (P : Fitted.Plan α)
def axis (y : Bits) := repeated P.b (levels P y+1)
def bits (y : Bits) := bitsUsed (axis P y)
def rank (y : Bits) := pairLength (axis P y)
def padded (y : Bits) := extraFor (counts y).fst (axis P y)+1
def rounds (y : Bits) := padded P y*((D P y)^10+(D P y)^10)

def getBits : Calc (bits P) :=
  ((Calc.const P.b.width).mul (getHeight P)).cast (fun y =>
    (repeatShape P.b (levels P y+1)).right.right.symm)
def getRank : Calc (rank P) := (Calc.const 1).add ((getBits P).add (getBits P))
def getPadded : Calc (padded P) :=
  (getN.add (getRank P)).cast (by
    intro y
    unfold rank pairLength padded extraFor
    rw [Nat.add_comm 1, Nat.add_assoc (counts y).fst])
def getGap := (getScale P).pow (P.L-3)
def getRounds : Calc (rounds P) :=
  let f := (getScale P).pow 10
  (getPadded P).mul (f.add f)

theorem bound (y : Bits) :
    2^rank P y ≤ 2*(D P y)^(P.L+P.L+2) :=
  periodScale P.sized (levels P y+1)

def getPeriod : Calc (fun y => 2^rank P y) :=
  (getRank P).exp (((Cost.fixed 2).mul ((scaleFee P).pow (P.L+P.L+2))).less (bound P))
#print axioms bound
end SatReview.Gen.Hist.VM.Dimensions

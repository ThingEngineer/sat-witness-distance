import TileCross
namespace SatReview.Gen.Hist
open Names
variable {d : Input} {x y : Axis} {b : Box}

theorem sumParts (e : d.axes = [(x,y)]) (F : Nat → Nat) :
    sumFirst F (record d).next = sumFirst F (secondAxis d x y).next +
    tileTotal d x y (fun u v => F (cellId d x y u v)) := by
  rw [(scoreSplit e).left]
  unfold tiles
  rw [(patchSize _ _ _).left,breakSum,gridSum]
  rfl

theorem lossPair (d : Input) (z : Word (owners d).length) (s t : Nat) :
    cachedLoss d z (2*s)+cachedLoss d z (2*t) =
      sumFirst (fun k => chargeAt d z k s + chargeAt d z k t) (record d).next := by
  rw [cacheEq,computeEq,cacheEq,computeEq,addSums]
  unfold chargeAt
  rw [partitionLoss,partitionLoss]
  rfl

def signedSide (d : Input) (x y : Axis) (z : Word (owners d).length) (b : Box) (pos : Bool) :=
  tileTotal d x y (cellPart d x y z b pos)

theorem physicalCross (o : LayoutOK d) (e : d.axes = [(x,y)])
    (z : Word (owners d).length) (h : Aligned (bitsUsed x) b) :
    let f := fun t => cachedLoss d z (2*t)
    diag f b + 2*signedSide d x y z b false =
    off f b + 2*signedSide d x y z b true := by
  let a := fun k => diag (chargeAt d z k) b
  let c := fun k => off (chargeAt d z k) b
  have eq := sumCongr a c (secondAxis d x y).next (fun _ lt => cancelHelpers o e z h lt)
  have ad : diag (fun t => cachedLoss d z (2*t)) b = sumFirst a (record d).next :=
    lossPair d z _ _
  have cd : off (fun t => cachedLoss d z (2*t)) b = sumFirst c (record d).next :=
    lossPair d z _ _
  dsimp only
  rw [ad,cd,sumParts e a,sumParts e c,eq,Nat.add_assoc,Nat.add_assoc]
  exact congrArg (fun n => sumFirst c (secondAxis d x y).next + n) (tilesCross o e z h)

def tileGap (d : Input) (x y : Axis) (z : Word (owners d).length) (b : Box) :=
  delta (signedSide d x y z b true) (signedSide d x y z b false)

theorem physicalMixed (o : LayoutOK d) (e : d.axes = [(x,y)])
    (z : Word (owners d).length) (P j : Nat) :
    let b := rectangle P (2^bitsUsed x) j
    mixed (fun t => cachedLoss d z (2*t)) b = 2*tileGap d x y z b :=
  crossDelta (physicalCross o e z (alignedRectangle _ _ _))

#print axioms sumParts
#print axioms lossPair
#print axioms physicalCross
#print axioms physicalMixed
end SatReview.Gen.Hist

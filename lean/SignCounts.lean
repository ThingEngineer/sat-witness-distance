import NormTiles
namespace SatReview.Gen.Hist
open Names
variable {d : Input} {x y : Axis} {b : Box}

def oppositeCount (w : Bool → Nat) (x y : Bool) := w (!(x == y))

theorem crossSigns (w : Bool → Nat) (x X y Y : Bool) :
    oppositeCount w x y + oppositeCount w X Y + 2*part w x X y Y false =
    oppositeCount w X y + oppositeCount w x Y + 2*part w x X y Y true := by
  have same (a c : Nat) : a+c+0 = c+a+0 := Nat.add_comm a c
  have flip (a c : Nat) : a+a+2*c = c+c+2*a := by
    rw [Nat.succ_mul 1,Nat.succ_mul 1,Nat.one_mul,Nat.one_mul,Nat.add_comm]
  cases x <;> cases X <;> cases y <;> cases Y <;>
    first | rfl | exact same _ _ | exact flip _ _

def negCell (d : Input) (x y : Axis) (z : Word (owners d).length) (t u v : Nat) :=
  oppositeCount (votes d z (cellId d x y u v)) (colBit d x u t) (rowValAt d x y v t)

def negative (d : Input) (x y : Axis) (z : Word (owners d).length) (t : Nat) :=
  tileTotal d x y (negCell d x y z t)

theorem tileAdd (d : Input) (x y : Axis) (f g : Nat → Nat → Nat) :
    tileTotal d x y f + tileTotal d x y g =
    tileTotal d x y (fun i j => f i j + g i j) := by
  unfold tileTotal
  rw [← addSums]
  apply sumCongr
  intro i _
  exact (addSums _ _ _).symm

theorem signCross (o : LayoutOK d) (e : d.axes = [(x,y)])
    (z : Word (owners d).length) (h : Aligned (bitsUsed x) b) :
    diag (negative d x y z) b + 2*signedSide d x y z b false =
    off (negative d x y z) b + 2*signedSide d x y z b true := by
  unfold diag off negative
  rw [tileAdd,tileAdd]
  apply sumCross
  intro u _
  apply sumCross
  intro v _
  have w : colBit d x u b.ul = colBit d x u b.ll := (firstMatch o e h.west).right u
  have r : colBit d x u b.ur = colBit d x u b.lr := (firstMatch o e h.east).right u
  have n : rowValAt d x y v b.ul = rowValAt d x y v b.ur := (secondMatch o e h.north).right v
  have s : rowValAt d x y v b.ll = rowValAt d x y v b.lr := (secondMatch o e h.south).right v
  dsimp only [negCell]
  rw [← w,← r,← n,← s]
  exact crossSigns _ _ _ _ _

theorem bilinearMixed (o : LayoutOK d) (e : d.axes = [(x,y)])
    (z : Word (owners d).length) (P j : Nat) :
    let b := rectangle P (2^bitsUsed x) j
    mixed (fun t => cachedLoss d z (2*t)) b = mixed (negative d x y z) b :=
  (physicalMixed o e z P j).trans
    (crossDelta (signCross o e z (alignedRectangle _ _ _))).symm

#print axioms crossSigns
#print axioms tileAdd
#print axioms signCross
#print axioms bilinearMixed
end SatReview.Gen.Hist

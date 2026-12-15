import TileValue
namespace SatReview.Gen.Hist
open Names
variable {d : Input} {x y : Axis} {u v : Nat} {b : Box}

def cellPart (d : Input) (x y : Axis) (z : Word (owners d).length) (b : Box)
    (pos : Bool) (u v : Nat) :=
  part (votes d z (cellId d x y u v))
    (colBit d x u b.ul) (colBit d x u b.ur)
    (rowValAt d x y v b.ul) (rowValAt d x y v b.ll) pos

theorem cellCross (o : LayoutOK d) (e : d.axes = [(x,y)])
    (z : Word (owners d).length) (h : Aligned (bitsUsed x) b)
    (hu : u < (firstAxis d x).value.length) (hv : v < (secondAxis d x y).value.length) :
    let f := chargeAt d z (cellId d x y u v)
    diag f b + 2*cellPart d x y z b false u v =
    off f b + 2*cellPart d x y z b true u v := by
  have w : colBit d x u b.ul = colBit d x u b.ll := (firstMatch o e h.west).right u
  have r : colBit d x u b.ur = colBit d x u b.lr := (firstMatch o e h.east).right u
  have n : rowValAt d x y v b.ul = rowValAt d x y v b.ur := (secondMatch o e h.north).right v
  have s : rowValAt d x y v b.ll = rowValAt d x y v b.lr := (secondMatch o e h.south).right v
  have l (t : Nat) : chargeAt d z (cellId d x y u v) t =
      2 * votes d z (cellId d x y u v) (!(colBit d x u t && rowValAt d x y v t)) := by
    unfold chargeAt
    rw [outputCost _ _ (cellTerminal o e hu hv),cellBit o e hu hv]
  dsimp only
  unfold diag off
  rw [l,l,l,l,← w,← r,← n,← s]
  exact crossGate _ _ _ _ _

def tileTotal (d : Input) (x y : Axis) (F : Nat → Nat → Nat) :=
  sumFirst (fun u => sumFirst (F u) (secondAxis d x y).value.length)
    (firstAxis d x).value.length

theorem sumCross (m : Nat) (a c p n : Nat → Nat)
    (eq : ∀ i, i < m → a i+2*n i = c i+2*p i) :
    sumFirst a m + 2*sumFirst n m = sumFirst c m + 2*sumFirst p m := by
  rw [← scaleSum,← scaleSum,← addSums,← addSums]
  exact sumCongr _ _ _ eq

theorem tilesCross (o : LayoutOK d) (e : d.axes = [(x,y)])
    (z : Word (owners d).length) (h : Aligned (bitsUsed x) b) :
    tileTotal d x y (fun u v => diag (chargeAt d z (cellId d x y u v)) b) +
      2*tileTotal d x y (cellPart d x y z b false) =
    tileTotal d x y (fun u v => off (chargeAt d z (cellId d x y u v)) b) +
      2*tileTotal d x y (cellPart d x y z b true) := by
  apply sumCross
  intro u hu
  apply sumCross
  intro v hv
  exact cellCross o e z h hu hv

#print axioms cellCross
#print axioms sumCross
#print axioms tilesCross
end SatReview.Gen.Hist

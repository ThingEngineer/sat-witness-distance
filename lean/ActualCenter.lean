import MassGrid
namespace SatReview.Gen.Hist
open Names
variable {d : Input} {x y : Axis} {P m u v : Nat}

structure FairAxes (d : Input) (x y : Axis) (P : Nat) : Prop where
  col : ∀ u, u < (firstAxis d x).value.length → fair P (colBit d x u)
  row : ∀ v, v < (secondAxis d x y).value.length → fair P (rowValAt d x y v)

def totalMass (d : Input) (x y : Axis) :=
  (firstAxis d x).value.length * (secondAxis d x y).value.length * 13

theorem cellCenter (o : LayoutOK d) (e : d.axes = [(x,y)]) (z : Word (owners d).length)
    (axes : FairAxes d x y P) (s : Nat)
    (hu : u < (firstAxis d x).value.length) (hv : v < (secondAxis d x y).value.length) :
    HalfMass 13 P (fun t => negCell d x y z (mix (2^bitsUsed x) s t) u v) ∧
    HalfMass 13 P (fun t => negCell d x y z (mix (2^bitsUsed x) t s) u v) := by
  let k := cellId d x y u v
  have w : votes d z k true + votes d z k false = 13 :=
    (terminalWeight d z _ (cellTerminal o e hu hv)).left
  have h := fairCell (votes d z k) (axes.col u hu) (axes.row v hv)
  have a := (h (rowValAt d x y v s)).left
  have c := (h (colBit d x u s)).right
  rw [w] at a c
  have ueq (i j : Nat) :
      colBit d x u (mix (2^bitsUsed x) i j) = colBit d x u j :=
    (firstMatch o e (mixBits _ _ _).left).right _
  have veq (i j : Nat) :
      rowValAt d x y v (mix (2^bitsUsed x) i j) = rowValAt d x y v i :=
    ((secondMatch o e (mixBits _ _ _).right).right _).symm
  constructor
  · apply halfMove a
    intro t
    unfold negCell
    rw [ueq,veq]
  · apply halfMove c
    intro t
    unfold negCell
    rw [ueq,veq]

theorem actualCenter (o : LayoutOK d) (e : d.axes = [(x,y)]) (z : Word (owners d).length)
    (hm : 0 < m) (axes : FairAxes d x y (m*2^bitsUsed x)) :
    Centered (totalMass d x y) (m*2^bitsUsed x) (2^bitsUsed x) (negative d x y z) := by
  have h (s : Nat) (_ : s < m*2^bitsUsed x) :
      HalfMass (totalMass d x y) (m*2^bitsUsed x)
        (fun t => negative d x y z (mix (2^bitsUsed x) s t)) :=
    halfGrid (fun i j t => negCell d x y z (mix (2^bitsUsed x) s t) i j)
      (fun _ _ a b => (cellCenter o e z axes s a b).left)
  exact ⟨globalCenter hm (powPos _) h,h,fun s _ =>
    halfGrid (fun i j t => negCell d x y z (mix (2^bitsUsed x) t s) i j)
      (fun _ _ a b => (cellCenter o e z axes s a b).right)⟩

#print axioms cellCenter
#print axioms actualCenter
end SatReview.Gen.Hist

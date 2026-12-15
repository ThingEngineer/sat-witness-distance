import CancelHelpers
namespace SatReview.Gen.Hist
open Names
variable {d : Input} {x y : Axis} {u v : Nat}

def cellId (d : Input) (x y : Axis) (u v : Nat) :=
  (secondAxis d x y).next + (u*(secondAxis d x y).value.length+v)

theorem rowMajor {u v m n : Nat} (a : u < m) (c : v < n) : u*n+v < m*n := by
  have e := Nat.mul_le_mul_right n a
  rw [Nat.succ_mul] at e
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left c _) e

theorem cellTerminal (o : LayoutOK d) (e : d.axes = [(x,y)])
    (hu : u < (firstAxis d x).value.length) (hv : v < (secondAxis d x y).value.length) :
    terminal d (cellId d x y u v) := by
  have w := (scoreSplit e).right.right _ (evalValid o.axis 0).right
  have g := (patchIndex hu hv w.tile).left
  let j := u*(secondAxis d x y).value.length+v
  have l : j < (tiles d x y).value.length := by
    unfold tiles
    rw [(patchSize _ _ _).right]
    exact rowMajor hu hv
  have h := outputHit (tiles d x y).value j l
  have a : (tiles d x y).value.getD j root = aux (cellId d x y u v) := g
  rw [a] at h
  unfold terminal
  rw [(scoreSplit e).right.left,usesJoin]
  exact h

def colBit (d : Input) (x : Axis) (u t : Nat) :=
  wireAt (evenScore d t) (firstAxis d x).value u

def rowValAt (d : Input) (x y : Axis) (v t : Nat) :=
  wireAt (evenScore d t) (secondAxis d x y).value v

theorem cellBit (o : LayoutOK d) (e : d.axes = [(x,y)])
    (hu : u < (firstAxis d x).value.length) (hv : v < (secondAxis d x y).value.length)
    (t : Nat) :
    evenScore d t (cellId d x y u v) = (colBit d x u t && rowValAt d x y v t) := by
  have w := (scoreSplit e).right.right (evenScore d t) (evalValid o.axis _).right
  have g : evenScore d t (cellId d x y u v) =
      maj (colBit d x u t) (rowValAt d x y v t) (evenScore d t 0) :=
    (patchIndex hu hv w.tile).right
  rw [g,evenRoot o]
  cases colBit d x u t <;> cases rowValAt d x y v t <;> rfl

#print axioms rowMajor
#print axioms cellTerminal
#print axioms cellBit
end SatReview.Gen.Hist

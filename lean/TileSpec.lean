import TileRow
namespace SatReview.Gen.Hist.VM.Tile
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def line (x : Aux) (ys : Signals) (i : Nat) :=
  (eachLog (p:=Hist.term x) (fun y => majLog x y root true) ys i).gates
def grid (xs ys : Signals) (i : Nat) :=
  (pairsLog (f:=Hist.term) (fun x y => majLog x y root true) xs ys i).gates
theorem emptyRight (gs : Gates) : gs++[] = gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih => exact congrArg (List.cons g) ih
theorem lineStep (x y : Aux) (ys : Signals) (i : Nat) :
    line x (y::ys) i = Gate.maj x y root i true :: line x ys (i+1) := by
  exact congrArg (List.cons (Gate.maj x y root i true)) (emptyRight (line x ys (i+1)))
def nested (xs ys : Signals) (i : Nat) :=
  (eachLog (p:=fun x => arm x ys)
    (fun x => eachLog (p:=Hist.term x) (fun y => majLog x y root true) ys) xs i).gates
theorem reduce (xs ys : Signals) (i : Nat) : grid xs ys i = nested xs ys i :=
  emptyRight (nested xs ys i)
theorem gridStep (x : Aux) (xs ys : Signals) (i : Nat) :
    grid (x::xs) ys i = line x ys i ++ grid xs ys (arm x ys i).next := by
  rw [reduce]
  rfl
theorem send (xs ys : Signals) (u : Bits) : pending (xs++ys) u = pending ys (pending xs u) := by
  induction xs generalizing u with
  | nil => rfl
  | cons x _ ih => exact ih (token (outKey x) u)
theorem joinOut (x : Aux) (xs ys : Signals) (i : Nat) (u : Bits) :
    pending (patch (x::xs) ys i).value u =
      pending (patch xs ys (arm x ys i).next).value (pending (arm x ys i).value u) :=
  send (arm x ys i).value (patch xs ys (arm x ys i).next).value u
#print axioms emptyRight
#print axioms lineStep
#print axioms reduce
#print axioms gridStep
#print axioms send
#print axioms joinOut
end SatReview.Gen.Hist.VM.Tile

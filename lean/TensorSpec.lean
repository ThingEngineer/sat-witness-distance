import TensorIssue
namespace SatReview.Gen.Hist.VM.Tensor
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def arm (x : Aux) (ys : Signals) := productArm x ys
def patch (xs ys : Signals) := pairsOf timesRel xs ys
def line (x : Aux) (ys : Signals) (i : Nat) :=
  (eachLog (p:=timesRel x) (timesLog x) ys i).gates
def grid (xs ys : Signals) (i : Nat) :=
  (pairsLog timesLog xs ys i).gates
theorem lineStep (x y : Aux) (ys : Signals) (i : Nat) :
    line x (y::ys) i = (timesLog x y i).gates ++ line x ys (i+4) :=
  congrArg (fun gs => (timesLog x y i).gates ++ gs) (Tile.emptyRight (line x ys (i+4)))
def nested (xs ys : Signals) (i : Nat) :=
  (eachLog (p:=fun x => arm x ys) (fun x => eachLog (p:=timesRel x) (timesLog x) ys) xs i).gates
theorem gridStep (x : Aux) (xs ys : Signals) (i : Nat) :
    grid (x::xs) ys i = line x ys i ++ grid xs ys (arm x ys i).next :=
  Tile.emptyRight (nested (x::xs) ys i)
theorem joinOut (x : Aux) (xs ys : Signals) (i : Nat) (u : Bits) :
    pending (patch (x::xs) ys i).value u =
      pending (patch xs ys (arm x ys i).next).value (pending (arm x ys i).value u) :=
  Tile.send (arm x ys i).value (patch xs ys (arm x ys i).next).value u
theorem armSize (x : Aux) (ys : Signals) (i : Nat) :
    (arm x ys i).next = i+4*ys.length := by
  induction ys generalizing i with
  | nil => rw [List.length_nil,Nat.mul_zero]; rfl
  | cons y ys ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm (4*ys.length),← Nat.add_assoc]
    exact ih (i+4)
theorem patchSize (xs ys : Signals) (i : Nat) :
    (patch xs ys i).next = i+4*(xs.length*ys.length) := by
  induction xs generalizing i with
  | nil => rw [List.length_nil,Nat.zero_mul,Nat.mul_zero]; rfl
  | cons x xs ih =>
    have k := ih (arm x ys i).next
    rw [List.length_cons,Nat.succ_mul xs.length,Nat.add_comm _ ys.length,Nat.mul_add,← Nat.add_assoc,← armSize x ys i]
    exact k
#print axioms lineStep
#print axioms gridStep
#print axioms joinOut
#print axioms armSize
#print axioms patchSize
end SatReview.Gen.Hist.VM.Tensor

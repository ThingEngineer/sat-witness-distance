import EmitTrace
namespace SatReview.Gen.Hist.VM.Emit
open Names Iso Aff Selector Schedule Query Forge
def labelLog : Logged label := fun i => single (.alloc (plain i))
def specialLog : Logged special := fun i => single (.alloc (liftA (aux i)))
def forceLog (x : Wire) : Logged (force x) := fun _ => single (.pin x)
def linkLog (x : Wire) (a : Aux) : Logged (Gen.link x a) := fun _ => single (.bridge x a)
def emitLog (x y z : Aux) : Logged (emitA x y z) := fun _ => single (.raw x y z)
def logicLog (f : Op2) (x y : Wire) : Logged (Gen.binary f x y) :=
  fun i => single (.logic f x y i)
def majLog (x y z : Aux) (t : Bool) : Logged (majority x y z t) :=
  fun i => single (.maj x y z i t)
def convertLog (x : Wire) : Logged (convert x) := by
  unfold convert Gen.after
  apply resetLog
  exact seqLog specialLog (fun _ => seqLog (linkLog _ _) (fun _ => unitLog _))
def dataLog (x : Aux) : Logged (dataBit x) := by
  unfold dataBit
  exact seqLog labelLog (fun _ => seqLog (linkLog _ _) (fun _ => unitLog _))

def allocLog (n : Nat) : Logged (allocate n) := by
  unfold allocate
  apply resetLog
  apply seqLog
  · apply stepLog
    exact fun _ _ => seqLog labelLog (fun _ => unitLog _)
  · exact fun _ => seqLog labelLog (fun _ => seqLog labelLog (fun _ => unitLog _))

theorem convertTrace (x : Wire) (i : Nat) :
    (convertLog x i).gates = [.alloc (liftA (aux i)),.bridge x (aux i)] := rfl

theorem logicTrace (x y : Wire) (f : Op2) (i : Nat) :
    (logicLog f x y i).gates = [.logic f x y i] := rfl
#print axioms convertTrace
#print axioms logicTrace
end SatReview.Gen.Hist.VM.Emit

import TrialDigit
namespace SatReview.Gen.Hist.VM.Trial
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start
structure Job where
  e : Nat
  i : Nat
  xs : Bus
  v : Nat
  sub : Bool

namespace Job
variable (a : Job)
def w := a.xs.length
def z := consts a.e
def rhs := number a.z a.w a.v
def op := adderStep a.z a.xs a.rhs a.sub
def init : Bus × Wire := ([],if a.sub then a.z.one else a.z.zero)
def acc (j : Nat) := steps a.op a.init j a.i
def logAt (j : Nat) := (stepLog (p:=a.op) (x:=a.init) (n:=j)
  (fun _ t => seqLog (fullLog _ _ _) (fun pair => unitLog (pair.fst::t.fst,pair.snd))) a.i).gates
def keyAt (j : Nat) := a.i + 5*j
def X (j : Nat) := a.xs.getD j a.z.zero
def C (j : Nat) := (a.acc j).value.snd
def D (j : Nat) := (a.acc j).value.fst
def saved : Nat → Bus
  | 0 => []
  | j+1 => a.X j :: saved j

theorem fresh (j : Nat) : a.keyAt (j+1) = a.keyAt j + 5 := by
  rw [keyAt,keyAt,Nat.mul_succ,← Nat.add_assoc]
theorem keyEq (j : Nat) : (a.acc j).next = a.keyAt j :=
  plusNext a.z j a.xs a.rhs a.sub a.i
theorem carryEq (j : Nat) : a.C (j+1) = plain (a.keyAt j + 4) :=
  congrArg (fun n => plain (n+4)) (a.keyEq j)
theorem diffEq (j : Nat) : a.D (j+1) = plain (a.keyAt j + 1) :: a.D j :=
  congrArg (fun n => plain (n+1)::a.D j) (a.keyEq j)
theorem logEq (j : Nat) (l : j < a.w) :
    a.logAt (j+1) = a.logAt j ++ (fullLog (a.X j)
      (flipIf (digitWire a.e a.v j) a.sub) (a.C j) (a.keyAt j)).gates := by
  have y : a.rhs.getD j a.z.zero = digitWire a.e a.v j :=
    rangeGet (constWire a.z a.v) _ _ [] j l
  rw [← y,← a.keyEq]
  rfl
end Job
#print axioms Job.fresh
#print axioms Job.keyEq
#print axioms Job.carryEq
#print axioms Job.diffEq
#print axioms Job.logEq
end SatReview.Gen.Hist.VM.Trial

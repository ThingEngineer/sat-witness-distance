import TrialPickStep
namespace SatReview.Gen.Hist.VM.Trial
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start
structure Pick where
  p : Constants
  i : Nat
  c : Wire
  xs : Bus
  ys : Bus

namespace Pick
variable (a : Pick)
def w := a.xs.length
def acc (j : Nat) := muxes a.p a.c a.xs a.ys j a.i
def logAt (j : Nat) := (stepLog (p:=muxStep a.p a.c a.xs a.ys) (x:=[]) (n:=j)
  (fun _ t => seqLog (muxLog _ _ _) (fun bit => unitLog (bit::t))) a.i).gates
def keyAt (j : Nat) := a.i + 3*j
def X (j : Nat) := a.xs.getD j a.p.zero
def Y (j : Nat) := a.ys.getD j a.p.zero
def D (j : Nat) := (a.acc j).value
def circuit := Gen.choose a.p a.w a.c a.xs a.ys a.i
def records := (chooseLog a.p a.w a.c a.xs a.ys a.i).gates

theorem fresh (j : Nat) : a.keyAt (j+1) = a.keyAt j + 3 := by
  rw [keyAt,keyAt,Nat.mul_succ,← Nat.add_assoc]
theorem keyEq (j : Nat) : (a.acc j).next = a.keyAt j :=
  Gen.chooseNext a.p j a.c a.xs a.ys a.i
theorem diffEq (j : Nat) : a.D (j+1) = plain (a.keyAt j + 2) :: a.D j :=
  congrArg (fun n => plain (n+2)::a.D j) (a.keyEq j)
theorem logEq (j : Nat) :
    a.logAt (j+1) = a.logAt j ++ (muxLog a.c (a.X j) (a.Y j) (a.keyAt j)).gates := by
  rw [← a.keyEq]
  rfl
theorem indexEq : a.circuit.next = a.keyAt a.w := a.keyEq _
theorem recordEq : a.records = a.logAt a.w := nilEnd _
theorem wordEq : a.circuit.value = (a.D a.w).reverse := rfl
end Pick
#print axioms Pick.fresh
#print axioms Pick.keyEq
#print axioms Pick.diffEq
#print axioms Pick.logEq
#print axioms Pick.indexEq
#print axioms Pick.recordEq
#print axioms Pick.wordEq
end SatReview.Gen.Hist.VM.Trial

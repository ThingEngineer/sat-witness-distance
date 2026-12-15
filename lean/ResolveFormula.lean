import ResolveClause
namespace SatReview.Gen.Hist.VM.Resolve
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
variable {n : Nat}
structure Request (n : Nat) where
  p : Constants
  xs : Bus
  i : Nat
  f : CNF n

variable (a : Request n)
def op (k : Nat) (c : Wire) :=
  clauseStep a.p a.xs ((unpack a.f).getD k []) c
def part (k : Nat) := steps (op a) a.p.one k a.i
def logPart (k : Nat) :=
  (stepLog (p:=op a) (x:=a.p.one) (n:=k)
    (fun j c => rowLog a.p a.xs ((unpack a.f).getD j []) c) a.i).gates

theorem sourceAt (f : CNF n) (k : Nat) :
    (unpack f).getD k [] = clause (f.getD k []) := by
  induction k generalizing f with
  | zero => cases f <;> rfl
  | succ k ih =>
    cases f with
    | nil => rfl
    | cons _ xs => exact ih xs

theorem logStep (k : Nat) :
    logPart a (k+1) = logPart a k ++ (rowLog a.p a.xs (clause (a.f.getD k []))
      (part a k).value (part a k).next).gates := by
  rw [← sourceAt]
  unfold logPart part stepLog
  dsimp only [stepsLog,seqLog,appendTrace,Nat.add,op]

theorem partStep (k : Nat) : (part a (k+1)).next = (part a k).next+3 ∧
    (part a (k+1)).value = plain ((part a k).next+2) := ⟨rfl,rfl⟩

theorem fresh (k : Nat) : (part a k).next = a.i+3*k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [(partStep a k).left,ih,Nat.mul_succ,← Nat.add_assoc]
#print axioms sourceAt
#print axioms logStep
#print axioms partStep
#print axioms fresh
end SatReview.Gen.Hist.VM.Resolve

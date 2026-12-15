import RestrictReady
namespace SatReview.Gen.Hist.VM.Intake
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
open UnaryCalc
def lengthE := UnaryCalc.source
def repeats (d : Nat) : Expr (fun a => BoostSAT.calls d a.x.length) :=
  ((lengthE.add lengthE).add (Expr.const d)).succ
def slots (m : Program) : Expr (fun a => BoostSAT.width m a.x.length) :=
  let e := lengthE.add (lengthE.mul (lengthE.add (Expr.const 5)))
  (Expr.const m.clock.factor).mul (e.succ.pow m.clock.power)
def printK (d : Nat) := unaryOut (repeats d)
def prepareFee (m : Program) (d : Nat) :=
  (clockBudget Cook.prepareFee.clock).add
    ((clockBudget (printK d).fee.clock).add (clockBudget (slots m).cost.clock))
def calculate (m : Program) (d : Nat) :=
  connect Cook.prepare (connect (printK d).code (slots m).listing)

theorem prepareWithTail (x : Bits) (r : Bank) :
    Runs Cook.prepare (x::VM.zeros 10++r) (Cook.prepareFee.clock.bound x.length)
      (EmitSAT.initialBank x r) := by
  have u := Cook.slide (Tableau.stem x) ([]::[]::[]::[]::[]::tally x.length::[]::[]::r)
  rw [← UnaryCalc.stemLength] at u
  exact Runs.grow ((Cook.prefixRun x ([]::[]::r)).thenRun u) (Cook.prepareFee.covers _)
#print axioms prepareWithTail
end SatReview.Gen.Hist.VM.Intake

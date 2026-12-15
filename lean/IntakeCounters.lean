import IntakePlan
namespace SatReview.Gen.Hist.VM.Intake
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def countP (m : Program) (d : Nat) : Piece :=
  ⟨(calculate m d).map Attempt.raiseReg,(prepareFee m d).clock⟩

def counters (x : Bits) (k u : Nat) (r : Bank) :=
  unary k []::Tableau.stem x::[]::[]::tally u::[]::[]::[]::tally x.length::[]::[]::r

theorem countOk (m : Program) (d : Nat) (x : Bits) (r : Bank) :
    Executes (countP m d) (x::VM.zeros 10++r)
      (counters x (BoostSAT.calls d x.length) (BoostSAT.width m x.length) r) := by
  let a := EmitSAT.initialArgs x
  have h : UnaryCalc.Fits a x.length := ⟨Nat.le_refl _,Nat.zero_le _,Nat.zero_le _⟩
  have p := ((printK d).run a [] [] r).grow ((printK d).fee.pays _ _ h)
  have q := ((slots m).run a (unary (BoostSAT.calls d x.length) []) [] r).grow
    ((slots m).cost.pays _ _ h)
  have l : x.length ≤ Flow.mass (x::VM.zeros 10++r) := Flow.field (.head _)
  exact (Attempt.frameRuns ((prepareWithTail x r).thenRun (p.thenRun q))).grow
    (Nat.le_trans ((prepareFee m d).covers _) (monotoneClock _ l))
#print axioms countOk
end SatReview.Gen.Hist.VM.Intake

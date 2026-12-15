import DirectGate
namespace SatReview.Gen.Hist.VM.Direct
open Names Iso Aff Selector
open Iso.Budget

def standalone (L : Nat) := envelopeBudget Budget.size Budget.size L

theorem soloCost {L : Nat} {y : Bits} (h : Selector.choose L y = false) :
    searchTime 0 y.length 0 0 (2^leading y) ≤ (standalone L).clock.bound y.length := by
  have r := Nat.le_trans (guarded h) ((ranksBudget L).covers _)
  have e := charges (Nat.zero_le _) (Nat.le_refl y.length) (Nat.zero_le _) (Nat.zero_le _) r
  exact Nat.le_trans e ((standalone L).covers y.length)

def gateTime (L s : Nat) := 1+(standalone L).clock.bound s+1+(1+(s+1))

theorem gateRun (L : Nat) (y : Bits) :
    Runs gate (result (solo y) (Selector.choose L y) []) (gateTime L y.length)
      (report L y::zeros 10) := by
  have a := pull4 (show At gate 0 (.take 4 1 1 115) from rfl)
    [] y [] [] (Selector.finalBit (Selector.choose L y)) (zeros 6)
  unfold report
  cases h : Selector.choose L y <;> rw [h] at a
  · rw [if_neg (by decide)]
    have r := (searchRun [] y [] 0 0).weaken (soloCost h)
    have z := shiftRoute embedded r
    exact ((a.join z).join (exitTag (recover y []) (untouched y []))).weaken (Nat.le_add_right _ _)
  · rw [if_pos rfl]
    exact (a.join (defer y)).weaken (Nat.le_add_left _ _)

def programCode (L : Nat) := connect (connect arrange (selector L)) gate

def programBudget (L : Nat) :=
  let one := fixed 1
  let a := ((fixed 2).mul Budget.size).add one
  let g := ((one.add (clockBudget (standalone L).clock)).add one).add
    (one.add (Budget.size.add one))
  ((a.add a).add (clockBudget (selectClock L))).add g

def program (L : Nat) := transducer (programCode L) 10 (programBudget L).clock

theorem conversion (L : Nat) :
    Converts (programCode L) 10 (programBudget L).clock (report L) := by
  intro y
  have a := ((arrangeRun y).thenRun (selectRun L (solo y) [])).thenRun (gateRun L y)
  exact ⟨zeros 7,a.grow ((programBudget L).covers y.length)⟩

theorem runReport (L : Nat) (y z : Bits) :
    run (program L) y z = (true,report L y) :=
  convertsProgram (conversion L) y z
#print axioms soloCost
#print axioms gateRun
#print axioms conversion
#print axioms runReport
end SatReview.Gen.Hist.VM.Direct

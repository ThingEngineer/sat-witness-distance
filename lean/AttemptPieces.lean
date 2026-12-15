import AttemptFrame
namespace SatReview.Gen.Hist.VM.Attempt
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def splitCost : Budget Schedule.splitTime :=
  together (together (Forge.lin 4 1) (Forge.lin 2 1)) (Forge.lin 2 1)
def splitP : Piece := ⟨Schedule.splitCode.map raiseReg,splitCost.clock⟩
def sizeP (c : Clock) : Piece := ⟨(VM.counter c).map raiseReg,(counterBudget c).clock⟩
def callP (m : Program) : Piece := ⟨(Decision.machine m.code).map raiseReg,
  (Decision.charge Budget.size (clockBudget m.clock)).clock⟩

theorem splitOk (x b : Bits) (t : Nat) (s : Bits) (r : Bank) :
    Executes splitP (x::[]::b::[]::tally t::[]::[]::s::r)
      (x::[]::b.drop t::[]::tally t::b.take t::[]::s::r) := by
  let h : Head := ⟨x,[],b,[]⟩
  have l : (tally t).length ≤ Flow.mass (x::[]::b::[]::tally t::[]::[]::s::r) :=
    Flow.field (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  rw [tallyLen] at l
  exact (frameRuns (Schedule.splitRun h s r t)).grow
    (Nat.le_trans (splitCost.covers _) (monotoneClock _ l))

theorem measure (c : Clock) (x : Bits) (r : Bank) :
    Executes (sizeP c) (x::[]::[]::[]::r) (x::[]::tally (c.bound x.length)::[]::r) := by
  have l : x.length ≤ Flow.mass (x::[]::[]::[]::r) := Flow.field (.head _)
  have h : Runs (VM.counter c) (x::[]::[]::[]::r) (counterTime c x.length)
      (x::[]::tally (c.bound x.length)::[]::r) := counterRun c (placed _) x r
  exact (frameRuns h).grow (Nat.le_trans ((counterBudget c).covers _) (monotoneClock _ l))

theorem invoke (m : Program) (x b : Bits) (l : b.length = fuel m x) (r : Bank) :
    Executes (callP m) (x::[]::b::[]::r) ([]::[]::[]::[(run m x b).fst]::r) :=
  (frameRuns (Decision.bounded m x b l r)).grow
    (monotoneClock _ (Flow.field (.head _)))
#print axioms splitOk
#print axioms measure
#print axioms invoke
end SatReview.Gen.Hist.VM.Attempt

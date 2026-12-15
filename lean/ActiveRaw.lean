import ActivePost
namespace SatReview.Gen.Hist.VM.Active
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def RunsOn (p : Piece) (x y : Bank) := Runs p.code x (p.clock.bound (VM.pack x).length) y
def under (n : Nat) (p : Piece) : Piece := ⟨rebase n p.code,p.clock⟩
variable {p q : Piece} {x y z : Bank}
theorem localRun (h : Executes p x y) (a : Bank) :
    RunsOn (under a.length p) (a++arena x) (a++arena y) :=
  (runSafe a h).grow (monotoneClock p.clock (packedTail a (arena x)))
theorem chain (h : RunsOn p x y) (g : RunsOn q y z) : RunsOn (Flow.join p q) x z := by
  have a := Runs.grow g (monotoneClock q.clock (outputSpace (c:=p.clock) h))
  exact (Runs.thenRun h a).grow ((Flow.joinFee p.clock q.clock).covers _)
def query (q : Chance) (m : Program) : Piece := ⟨Forward.stage q m,(Forward.stageFee q m).clock⟩
def cycle (q : Chance) (m : Program) :=
  Flow.join (under 11 Copy) (Flow.join (Active.query q m) (under 11 (post q m)))
def bank (h : Head) (t : Nat) (s : Bits) (v : HistoryState) (r : Bank) :=
  context h t s ++ arena (desk h.y v r)
#print axioms localRun
#print axioms chain
end SatReview.Gen.Hist.VM.Active

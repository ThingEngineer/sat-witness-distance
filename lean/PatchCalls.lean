import PatchSwap
namespace SatReview.Gen.Hist.VM.Patch
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def rawCost (c : Clock) : Budget (fun s => blockTime s (c.bound s)) :=
  let t := clockBudget c
  let s2 := timesK 2 Budget.size
  let t2 := timesK 2 t
  let one := Budget.fixed 1
  let move := ((s2.add s2).add t2).add t2
  let z := ((t.add (Budget.size.add (Budget.fixed 0))).add t2).add one
  (move.add one).add (t2.add (z.add (z.add z)))

def sampleP (m : Program) : Piece :=
  ⟨(executeBlock m.code).map Attempt.raiseReg,(rawCost m.clock).clock⟩
def defaultP (m : Program) : Piece :=
  ⟨(oracleCode m).map Attempt.raiseReg,(oracleBudget m.clock).clock⟩

theorem sampleOk (m : Program) (x b : Bits) (r : Bank) (h : b.length = fuel m x) :
    Executes (sampleP m) (x::[]::b::[]::r) ([]::(run m x b).snd::[]::[]::r) := by
  have a := blockRun m.code x b r
  rw [h] at a
  have p : Runs (executeBlock m.code) (x::[]::b::[]::r) (blockTime x.length (fuel m x))
      ([]::(run m x b).snd::[]::[]::r) := a
  have l : x.length ≤ Flow.mass (x::[]::b::[]::r) := Flow.field (.head _)
  exact (Attempt.frameRuns p).grow
    (Nat.le_trans ((rawCost m.clock).covers _) (monotoneClock _ l))

theorem defaultOk (m : Program) (x : Bits) (r : Bank) :
    Executes (defaultP m) (x::[]::[]::[]::r) ([]::(run m x []).snd::[]::[]::r) := by
  have p : Runs (oracleCode m) (x::[]::[]::[]::r) (oracleTime m.clock x.length)
      ([]::(run m x []).snd::[]::[]::r) := oracleRun m x r
  have l : x.length ≤ Flow.mass (x::[]::[]::[]::r) := Flow.field (.head _)
  exact (Attempt.frameRuns p).grow
    (Nat.le_trans ((oracleBudget m.clock).covers _) (monotoneClock _ l))
#print axioms sampleOk
#print axioms defaultOk
end SatReview.Gen.Hist.VM.Patch

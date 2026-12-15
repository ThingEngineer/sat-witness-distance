import ReplayFront
namespace SatReview.Gen.Hist.VM.Replay
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def initial : Piece := ⟨startCode.code,startFee.clock⟩
def pipeline (q : Chance) (m : Program) := Flow.join initial (Flow.join build (device q m))
def entry {e : Nat} (g : CNF (e+1)) (q : Chance) (v : HistoryState) (r : Bank) :=
  Start.beginAt [false] (putCNF g []) (historyBits v) (space (params g q v).r r)

theorem assembled {e : Nat} (g : CNF (e+1)) (q : Chance) (m : Program) (v : HistoryState)
    (h : Legal (params g q v) g) (sh : shrinking q (instanceAt q g) v) (r : Bank) :
    Executes (pipeline q m) (Replay.entry g q v r) (finish g q v r) := by
  let d := params g q v
  have a : Executes initial (Replay.entry g q v r) (prepared e d.r (prefixTape d) (putCNF g []) v r) :=
    Start.registerRun g v [false] (space d.r r)
  have b : Executes build (prepared e d.r (prefixTape d) (putCNF g []) v r) (start g q v r) :=
    buildOk e d.r (prefixTape d) (putCNF g []) v r
  exact Flow.link a (Flow.link b (runHistory g q m v h sh r))

theorem rankMachine {e : Nat} (g : CNF (e+1)) (q : Chance) (m : Program) (v : HistoryState)
    (h : Legal (params g q v) g) (sh : shrinking q (instanceAt q g) v) (r : Bank) (coins : Bits) :
    run (Flow.program (pipeline q m)) (VM.pack (arena (Replay.entry g q v r))) coins =
      (true,VM.pack (arena (finish g q v r))) :=
  Flow.execute (assembled g q m v h sh r) coins
#print axioms assembled
#print axioms rankMachine
end SatReview.Gen.Hist.VM.Replay

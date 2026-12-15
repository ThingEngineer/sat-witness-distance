import ReplayReach
namespace SatReview.Gen.Hist.VM.Replay
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def envelope (q : Chance) (m : Program) :=
  together Budget.size (together ((Budget.fixed 18).mul (Flow.accounts (sourceFee q m).clock))
    (Budget.fixed 1))
def historyFee (q : Chance) (m : Program) :=
  applyBudget (Series.feeH (Walsh.sideLength q)).clock (envelope q m)
def device (q : Chance) (m : Program) : Flow.Piece :=
  ⟨(Series.code (Walsh.sideLength q)).code,(historyFee q m).clock⟩

variable {e : Nat}
theorem runHistory (g : CNF (e+1)) (q : Chance) (m : Program) (v : HistoryState)
    (h : Legal (params g q v) g) (sh : shrinking q (instanceAt q g) v) (r : Bank) :
    Executes (device q m) (start g q v r) (finish g q v r) := by
  let d := params g q v
  let s := Flow.mass (start g q v r)
  have u := keySize g q m v sh (sourceBound g q v r)
  have t := Nat.le_trans (tapeSmall d) (Nat.succ_le_succ (Nat.mul_le_mul_left 18 u))
  have b := Series.outputTime (validJob g q v h) r
  exact b.grow (Nat.le_trans (monotoneClock (Series.feeH (Walsh.sideLength q)).clock
    (Nat.add_le_add_left t s)) ((historyFee q m).covers s))

theorem exactHistory (g : CNF (e+1)) (q : Chance) (m : Program) (v : HistoryState)
    (h : Legal (params g q v) g) (sh : shrinking q (instanceAt q g) v) (r : Bank)
    (coins : Bits) :
    run (Flow.program (device q m)) (VM.pack (arena (start g q v r))) coins =
      (true,VM.pack (arena (finish g q v r))) :=
  Flow.execute (runHistory g q m v h sh r) coins
#print axioms runHistory
#print axioms exactHistory
end SatReview.Gen.Hist.VM.Replay

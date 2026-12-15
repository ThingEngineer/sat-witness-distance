import QueryCompactClock
namespace SatReview.Gen.Hist.VM.Query
open Names Iso Aff Selector Schedule
def compiledCompact (q : Chance) (m : Program) := VM.compile 20 (closed (compactCode q m))
def enterCompact (q : Chance) (m : Program) (w : Bank) := physical 20 (closed (compactCode q m)) ⟨0,w⟩

theorem compactNative {n : Nat} (g : CNF (n+1)) (q : Chance) (m : Program)
    (v : HistoryState) (sh : shrinking q (instanceAt q g) v)
    (x j z s b : Bits) (r : Bank) (l : b.length ≤ blockWidthFor q m (instanceAt q g))
    (coins : Bits) :
    let d := instanceAt q g
    let t := blockWidthFor q m d
    let h : Head := ⟨x,putCNF g [],z,j⟩
    let w := initial h t s (compact (atStage d v)) b r
    let c := (compactFee q m).clock
    let size := (pack w).length
    rawTime c size ≤ (nativeFee c).clock.bound size ∧
      execute (compiledCompact q m) (rawTime c size) (enterCompact q m w) coins =
        (true,pack (dock h t s (answer q m d v b r))) := by
  let h : Head := ⟨x,putCNF g [],z,j⟩
  let d := instanceAt q g
  let t := blockWidthFor q m d
  have e : (counts h.y).fst = d.n := congrArg Prod.fst (countExact g)
  have u := compactRun q m d v h t s b r e
  have a := inputBound h t s (compact (atStage d v)) b r
  let c := (compactFee q m).clock
  have cost := Nat.le_trans (compactBound g q m v sh b l) (monotoneClock c a)
  have z1 := native u c cost 20 coins
  exact z1
#print axioms compactNative
end SatReview.Gen.Hist.VM.Query

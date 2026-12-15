import QueryClock
namespace SatReview.Gen.Hist.VM.Query
open Names Iso Aff Selector Schedule
def nativeCode (q : Chance) (m : Program) := VM.compile 20 (closed (stageCode q m))
def entry (q : Chance) (m : Program) (w : Bank) := physical 20 (closed (stageCode q m)) ⟨0,w⟩

theorem inputBound (h : Head) (t : Nat) (s : Bits) (a : RowsIn) (b : Bits) (r : Bank) :
    h.y.length ≤ (pack (initial h t s a b r)).length := by
  unfold initial slot regs
  rw [pack,frameLength,pack,frameLength]
  have v := Nat.mul_le_mul_right h.y.length (show 1 ≤ 2 by decide)
  rw [Nat.one_mul] at v
  exact Nat.le_trans (Nat.le_trans (Nat.le_trans v (Nat.le_succ _)) (Nat.le_add_right _ _))
    (Nat.le_add_left _ _)

theorem nativeStage {n : Nat} (g : CNF (n+1)) (q : Chance) (m : Program)
    (v : HistoryState) (sh : shrinking q (instanceAt q g) v)
    (x j z s b : Bits) (r : Bank) (l : b.length ≤ blockWidthFor q m (instanceAt q g))
    (coins : Bits) :
    let d := instanceAt q g
    let t := blockWidthFor q m d
    let h : Head := ⟨x,putCNF g [],z,j⟩
    let w := initial h t s (generate (atStage d v)) b r
    let c := (localFee q m).clock
    let size := (pack w).length
    rawTime c size ≤ (nativeFee c).clock.bound size ∧
      execute (nativeCode q m) (rawTime c size) (entry q m w) coins =
        (true,pack (dock h t s (answer q m d v b r))) := by
  let h : Head := ⟨x,putCNF g [],z,j⟩
  let d := instanceAt q g
  let t := blockWidthFor q m d
  have e : (counts h.y).fst = d.n := congrArg Prod.fst (countExact g)
  have u := stageExact q m d v h t s b r e
  have a := inputBound h t s (generate (atStage d v)) b r
  let c := (localFee q m).clock
  have cost := Nat.le_trans (localBound g q m v sh b l) (monotoneClock c a)
  have z1 := native u c cost 20 coins
  exact z1
#print axioms inputBound
#print axioms nativeStage
end SatReview.Gen.Hist.VM.Query

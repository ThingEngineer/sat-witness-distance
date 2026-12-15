import EmitStage
namespace SatReview.Gen.Hist.VM.Emit
open Names Iso Aff Selector Schedule Query Forge
def dockFee (q : Chance) (m : Program) :=
  together Budget.size (clockBudget (bankFee q m).clock)

theorem dockBound {n : Nat} (g : CNF (n+1)) (q : Chance) (m : Program)
    (v : HistoryState) (sh : shrinking q (instanceAt q g) v)
    (x j z s : Bits) (t : Nat) (r : Bank) :
    let h : Head := ⟨x,putCNF g [],z,j⟩
    let a := atStage (instanceAt q g) v
    (pack (docked h t s a r)).length ≤
      (dockFee q m).clock.bound (pack (Query.initial h t s blank [] r)).length := by
  let h : Head := ⟨x,putCNF g [],z,j⟩
  have u := blankSize h t s r
  have e := bankPaid g q m v sh r (inputBound h t s blank [] r) u.right
  dsimp only
  rw [docked,packPlus]
  exact Nat.le_trans (Nat.add_le_add u.left e) ((dockFee q m).covers _)

def fullClock (q : Chance) (m : Program) :=
  (applyClock (stageDevice q m).clock (dockFee q m).clock).clock

theorem gateStageCost {n : Nat} (g : CNF (n+1)) (q : Chance) (m : Program)
    (v : HistoryState) (sh : shrinking q (instanceAt q g) v)
    (x j z s : Bits) (r : Bank) :
    let d := instanceAt q g
    let t := blockWidthFor q m d
    let h : Head := ⟨x,putCNF g [],z,j⟩
    let w := pack (docked h t s (atStage d v) r)
    fuel (stageDevice q m) w ≤
      (fullClock q m).bound (pack (Query.initial h t s blank [] r)).length := by
  have e := dockBound g q m v sh x j z s (blockWidthFor q m (instanceAt q g)) r
  have l := monotoneClock (stageDevice q m).clock e
  exact Nat.le_trans l ((applyClock (stageDevice q m).clock (dockFee q m).clock).covers _)

def toClauseClock (q : Chance) (m : Program) :=
  (applyClock clauseDevice.clock (bankFee q m).clock).clock

theorem toClausePaid {n : Nat} (g : CNF (n+1)) (q : Chance) (m : Program)
    (v : HistoryState) (sh : shrinking q (instanceAt q g) v) (r : Bank) :
    let a := atStage (instanceAt q g) v
    fuel clauseDevice (pack (loaded a r)) ≤
      (toClauseClock q m).bound ((putCNF g []).length+(pack r).length) := by
  have e := bankPaid g q m v sh r (Nat.le_add_right _ (pack r).length) (Nat.le_add_left _ _)
  exact Nat.le_trans (monotoneClock clauseDevice.clock e)
    ((applyClock clauseDevice.clock (bankFee q m).clock).covers _)
#print axioms dockBound
#print axioms gateStageCost
#print axioms toClausePaid
end SatReview.Gen.Hist.VM.Emit

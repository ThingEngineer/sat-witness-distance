import GroveSize
namespace SatReview.Gen.Hist.VM.Grove
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial
def limitG (s : Nat) := K (s+s)
def budgetG : Budget limitG :=
  ((Budget.fixed 2).mul (together Budget.size Budget.size)).add (Budget.fixed 1)
def feeG (s : Bool) := applyBudget (Forge.price (treeCode s)) budgetG
def treeDevice (s : Bool) := timedDevice (treeCode s).code (feeG s).clock

theorem degreeG (s : Bool) : (treeDevice s).clock.power = 6 := by
  have t : (tightFee (feeG s).clock).clock.power = 6 := by
    unfold feeG
    rw [treePrice]
    cases s <;> rfl
  exact t

def endG (s : Bool) (g : Bits) (i : Nat) (xs : Signals) (r : Nat) (tail : Bank) :=
  let a := tree r s xs i
  arena (stage (tape (treeLog r s xs i).gates g) a.next [a.value] ++ ([]::tail))

theorem treeMachine (s : Bool) {g : Bits} {i r : Nat} {xs : Signals}
    (hi : i ≤ g.length) (l : xs.length = 2^r) (tail : Bank) (coins : Bits) :
    run (treeDevice s) (VM.pack (startG g i xs r tail)) coins =
      (true,VM.pack (endG s g i xs r tail)) := by
  let n := bytesG g i xs r tail
  have f := treeFields g i xs r tail
  have hn : n ≤ limitG n := by
    have u := Nat.mul_le_mul_right (n+n) (by decide : 1 ≤ 2)
    rw [Nat.one_mul] at u
    exact Nat.le_trans (Nat.le_add_right n n) (Nat.le_trans u (Nat.le_succ _))
  have k : K (i+2^r) ≤ limitG n :=
    kMono (Nat.add_le_add (Nat.le_trans hi f.left) (Nat.le_trans (Nat.le_of_eq l.symm)
      (Nat.le_of_succ_le f.right.right.left)))
  have h := signalRoom xs (Nat.le_trans f.right.left hn)
  have p := treeExact s l h k (Nat.le_trans (Nat.le_of_succ_le f.right.right.right) hn) g tail
  exact timedDeviceRun p.sound (feeG s).clock
    (Nat.le_trans ((treeCode s).paid.covers (limitG n)) ((feeG s).covers n)) coins
#print axioms degreeG
#print axioms treeMachine
end SatReview.Gen.Hist.VM.Grove

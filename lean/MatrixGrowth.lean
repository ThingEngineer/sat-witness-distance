import MatrixCount
namespace SatReview.Gen.Hist.VM.Matrix
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def growth (c : Clock) (s : Nat) := 2*s+2+4*c.bound s
def chargeRow (s : Nat) := growth stage.clock (space (limit s))
def rowFee : Budget chargeRow := 
  let b := applyBudget spaceCost.clock limitCost
  let c := Flow.growthFee stage.clock
  ⟨(applyBudget c.clock b).clock,fun s => Nat.le_trans
    (Nat.le_trans (c.covers _) (monotoneClock c.clock (spaceCost.covers (limit s))))
    ((applyBudget c.clock b).covers s)⟩
variable {xs ys : Signals} {p : Nat × Bits} {s i : Nat} {t : Bits}
theorem testSize (hi : i ≤ limit s) (a : (outputBits xs []).length ≤ s)
    (b : (outputBits ys []).length ≤ s) (h : (cellBits xs.length p t).length ≤ s) :
    Flow.mass (desk (tally i) i xs ys (cellBits xs.length p t) []) ≤ space (limit s) := by
  let cells := arena (panel (tally i) i xs ys ++ [cellBits xs.length p t])
  have w : s ≤ limit s := Nat.le_add_right _ _
  have z : limit s ≤ bound (limit s) := Nat.le_add_right _ _
  have m := Nat.le_trans w z
  have hg := Nat.le_trans (Nat.le_of_eq (tallyLen i)) (Nat.le_trans hi z)
  have ha := Nat.le_trans a m
  have hb := Nat.le_trans b m
  have ht := Nat.le_trans h m
  have hk : (Signal.digit i).length ≤ bound (limit s) :=
    Nat.le_trans (binSize _) (Nat.le_trans (Nat.mul_le_mul_left 2 hi) (Nat.le_add_left _ _))
  have v : ∀ y, y ∈ cells → y.length ≤ bound (limit s) := by
    repeat (apply Series.cell; first | assumption | exact Nat.zero_le _)
    intro y hy
    cases hy
  exact Nat.le_trans (Series.rooms cells [] v) (Nat.add_le_add_left (Nat.zero_le _) _)
#print axioms testSize
end SatReview.Gen.Hist.VM.Matrix

import RoundsPrefix
namespace SatReview.Gen.Hist.VM.Rounds
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def storageCost (q : Chance) (m : Program) :=
  applyBudget (storageFee Budget.size).clock
    (accounts (getScale (Schedule.params q m)).size.clock)
def bound (q : Chance) (m : Program) (d : Nat) :=
  d + (storageCost q m).clock.bound d
def cap (q : Chance) (m : Program) := together Budget.size (accounts (storageCost q m).clock)
theorem size {n : Nat} (g : CNF (n+1)) (q : Chance) (m : Program)
    (l : fitsAddress q g) (b : Bits) (e : coinBudget q m (instanceAt q g) ≤ b.length)
    (i : Nat) (a : i < stageCap q (instanceAt q g))
    {u : Nat} (h : (putCNF g []).length ≤ u) :
    (historyBits (before q m (instanceAt q g) i b)).length ≤ bound q m u := by
  let y := putCNF g []
  let D := votingScale q (instanceAt q g)
  let c := (getScale (Schedule.params q m)).size
  have j : votingScale q (instanceAt q g) ≤ c.clock.bound u := by
    rw [← scaleExact g q m]
    exact Nat.le_trans (c.pays y) (monotoneClock c.clock h)
  have z := Nat.le_trans (reachedSize g q m l b e i a) ((storageFee Budget.size).covers D)
  have k := Nat.le_trans z (monotoneClock (storageFee Budget.size).clock j)
  exact Nat.le_trans (Nat.le_trans k ((storageCost q m).covers u)) (Nat.le_add_left _ _)
def space (u : Nat) := (2*u+1)*52+u
def spaceFee : Budget space :=
  together ((lin 2 1).mul (Budget.fixed 52)) Budget.size
def envelope (q : Chance) (m : Program) := applyBudget spaceFee.clock (cap q m)
theorem within (q : Chance) (m : Program) (d : Nat) :
    space (bound q m d) ≤ (envelope q m).clock.bound d :=
  Nat.le_trans (spaceFee.covers _) ((envelope q m).covers _)
#print axioms size
#print axioms within
end SatReview.Gen.Hist.VM.Rounds

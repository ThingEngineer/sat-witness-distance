import FittedTable
namespace SatReview.Gen.Hist.VM.Fitted
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def scale (s : Nat) := (Budget.fixed (2^s*2^s)).mul Budget.size
def size (s L : Nat) := (scale s).power (L+L+16)
def data : Budget dataLimit :=
  let k := (Budget.fixed 2).mul (together (Budget.fixed 1) Budget.size)
  together ((together ((Budget.fixed 2).mul k) (Budget.fixed 2)).mul Budget.size) (Budget.fixed 1)
def fee (s L : Nat) := applyBudget data.clock (size s L)
variable {s L n : Nat} {b : Gen.Block} {g : CNF n} {m : Nat}
theorem scaleCap (p : 20 ≤ s) (u : (putCNF g []).length ≤ m) :
    scaleFor s g ≤ 2^s*2^s*m :=
  Nat.le_trans (scaleLinear p g) (Nat.mul_le_mul_left _ (Nat.le_trans (inputMinimum g) u))
theorem paid (p : 20 ≤ s) (u : (putCNF g []).length ≤ m) (d : Input)
    (z : (owners d).length ≤ (scaleFor s g)^(L+L+16)) :
    (ownerBits (owners d)).length ≤ (fee s L).clock.bound m := by
  have a := Nat.le_trans z (Nat.pow_le_pow_of_le_left (scaleCap p u) (L+L+16))
  exact Nat.le_trans (ownerSize d) (Nat.le_trans (dataMono a)
    (Nat.le_trans (data.covers _) ((fee s L).covers m)))
#print axioms scaleCap
#print axioms paid
end SatReview.Gen.Hist.VM.Fitted

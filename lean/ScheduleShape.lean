import DirectSurvival
namespace SatReview.Gen.Hist.VM.Schedule
open Names Iso Aff Selector
-- Exact sizes, including the address width charged in each row.
def axisCost (d w : Nat) := d+(7*w+2*d)*2^w + (0+28*d)
def pairCost (d w : Nat) := axisCost d w + (axisCost d w + 6*(d*d))

theorem axisExact (d : Nat) :
    axisSize (Walsh.explicitAxis d) = axisCost d (Walsh.addressWidth d) := by
  let k := Walsh.addressWidth d
  let b := Walsh.table k d
  have t := tabulated (Walsh.codeTable k (Walsh.codes k d)) d k
  have w : blockWidth b = d := t.right.left
  have r : b.rows.length = 2^k := t.left
  have u : b.width = k := rfl
  have z : tensorWidth [b] = d := (Walsh.explicitMoments d).right.right.left
  have a : axisSize [b] = fixedSize b + (0+28*d) := by rw [axisSize,z]; rfl
  have f : fixedSize b = d+(7*k+2*d)*2^k := by rw [fixedSize,w,r,u]
  exact a.trans (congrArg (fun n => n+(0+28*d)) f)

theorem tablesExact (d i : Nat) :
    pairBudget (copyPairs (Walsh.explicitAxis d) (Walsh.explicitAxis d) i) =
      pairCost d (Walsh.addressWidth d) * i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [copyPairs,pairBudget,(Walsh.explicitMoments d).right.right.left,axisExact,
      Nat.add_zero,ih,Nat.mul_succ,Nat.add_comm (_*i),pairCost,Nat.add_assoc,
      Nat.add_assoc (axisCost _ _)]
#print axioms axisExact
#print axioms tablesExact
end SatReview.Gen.Hist.VM.Schedule

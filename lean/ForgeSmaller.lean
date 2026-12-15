import ForgeBareDevice
namespace SatReview.Gen.Hist.VM.Forge
open Names Iso Aff Selector Schedule Query
theorem bareCost (a e : Bits) (r : Bank) :
    (pack (arena (bare a e r))).length =
      fieldsCost a.length 0 e.length 0 (pack r).length := by
  unfold arena bare measuring table
  repeat rw [emptyCost]
  rw [frameCost]
  repeat rw [emptyCost]
  rw [frameCost,emptyCost,emptyCost]
  have swap (x t : Nat) : 1+cellCost x t = cellCost x (1+t) := Nat.add_left_comm _ _ _
  have moveFour (x t : Nat) : 1+(1+(1+(1+cellCost x t))) = cellCost x (1+(1+(1+(1+t)))) := by
    repeat rw [swap]
  unfold fieldsCost
  rw [moveFour]
  repeat rw [← Nat.add_assoc]
  unfold cellCost
  repeat rw [← Nat.add_assoc]

theorem smaller (x : Input) (r : Bank) :
    (pack (arena (streams x r))).length ≤ (pack (arena (dataFor x r))).length := by
  rw [streams,bareCost,signsSize,dataFor,packedSize]
  exact fieldsMono (Nat.le_refl _) (Nat.zero_le _) (Nat.le_refl _) (Nat.zero_le _) (Nat.le_refl _)
#print axioms bareCost
#print axioms smaller
end SatReview.Gen.Hist.VM.Forge

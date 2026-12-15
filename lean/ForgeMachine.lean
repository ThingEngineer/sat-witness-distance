import ForgeCapacity
namespace SatReview.Gen.Hist.VM.Forge
open Names Iso Aff Selector Schedule Query
def registerFee := applyBudget produce.paid.clock ((Budget.fixed 3).mul Budget.size)
def rowMachine := device produce.code registerFee.clock

theorem preparedRows (x : Input) (r : Bank) :
    let w := arena (dataFor x r)
    Runs produce.code w (registerFee.clock.bound (pack w).length) (arena (result x r)) := by
  let s := (pack (arena (dataFor x r))).length
  have h := headers (record x).rows (owners x) r
  have u := produceOk x r (Nat.mul_le_mul_left 3 h.left) (generous h.right.left)
    (generous h.right.right)
  have z : produce.bill (3*s) ≤ registerFee.clock.bound s :=
    Nat.le_trans (produce.paid.covers (3*s)) (registerFee.covers s)
  exact u.sound.grow z

theorem rowMachineExact (x : Input) (r : Bank) (coins : Bits) :
    run rowMachine (pack (arena (dataFor x r))) coins =
      (true,pack (arena (result x r))) :=
  deviceRun (preparedRows x r) registerFee.clock (Nat.le_refl _) coins
#print axioms preparedRows
#print axioms rowMachineExact
end SatReview.Gen.Hist.VM.Forge

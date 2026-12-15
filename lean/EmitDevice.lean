import EmitLinear
namespace SatReview.Gen.Hist.VM.Emit
open Names Iso Aff Selector Schedule Query Forge
def linear : Clock := ⟨2331,1⟩
def machine := timedDevice mainCode.code linear

theorem exactBill (gs : Gates) (xs : Signals) (r : Bank) :
    Runs mainCode.code (input gs xs r) (total gs xs) (arena (finalBank gs xs r)) :=
  (twoPass xs (tape gs [false]) r).thenRun (gateSpan gs (spares xs) r)

theorem linearRun (gs : Gates) (xs : Signals) (r : Bank) :
    let w := input gs xs r
    Runs mainCode.code w (linear.bound (pack w).length) (arena (finalBank gs xs r)) := by
  let s := (pack (input gs xs r)).length
  have e : linear.bound s = 2331*(s+1) := by
    show 2331*(1*(s+1)) = _
    rw [Nat.one_mul]
  have h := Nat.le_trans (covered (encode gs xs) r) (Nat.le_succ s)
  exact (exactBill gs xs r).grow (Nat.le_trans (charge gs xs)
    (Nat.le_trans (Nat.mul_le_mul_left 2331 h) (Nat.le_of_eq e.symm)))

theorem machineDegree : machine.clock.power = 2 := rfl

theorem emits (gs : Gates) (xs : Signals) (r : Bank) (coins : Bits) :
    run machine (pack (input gs xs r)) coins =
      (true,pack (arena (finalBank gs xs r))) :=
  timedDeviceRun (linearRun gs xs r) linear (Nat.le_refl _) coins

theorem compiled (x : Input) (r : Bank) :
    let a := loaded x r
    Runs mainCode.code a (linear.bound (pack a).length) (arena (streams x r)) := by
  have u := linearRun (gatesFor x) (record x).value r
  rw [finalExact] at u
  exact u

theorem gateToStreams (x : Input) (r : Bank) (coins : Bits) :
    run machine (pack (loaded x r)) coins =
      (true,pack (arena (streams x r))) :=
  timedDeviceRun (compiled x r) linear (Nat.le_refl _) coins
#print axioms exactBill
#print axioms linearRun
#print axioms machineDegree
#print axioms emits
#print axioms compiled
#print axioms gateToStreams
end SatReview.Gen.Hist.VM.Emit

import EmitBudget
namespace SatReview.Gen.Hist.VM.Emit
open Names Iso Aff Selector Schedule Query Forge
def input (gs : Gates) (xs : Signals) (r : Bank) := arena (start (encode gs xs) r)
theorem packedLength (b : Bits) (r : Bank) :
    (pack (arena (start b r))).length = 4+cellCost b.length (13+(pack r).length) := by
  unfold arena start ready
  repeat rw [emptyCost]
  rw [frameCost]
  repeat rw [emptyCost]
  repeat rw [← Nat.add_assoc]

theorem covered (b : Bits) (r : Bank) : b.length ≤ (pack (arena (start b r))).length :=
  Nat.le_trans (frameFits b ([]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r)).left
    (packedTail [[],[],[],[]] (start b r))

theorem registerExact (gs : Gates) (xs : Signals) (r : Bank) :
    let a := input gs xs r
    Runs mainCode.code a (emitClock.bound (pack a).length) (arena (finalBank gs xs r)) := by
  have h := emitOk gs xs r
  have k := monotoneClock emitClock (covered (encode gs xs) r)
  exact h.sound.grow (Nat.le_trans (mainCode.paid.covers _) k)

theorem machineExact (gs : Gates) (xs : Signals) (r : Bank) (coins : Bits) :
    run emitter (pack (input gs xs r)) coins =
      (true,pack (arena (finalBank gs xs r))) :=
  timedDeviceRun (registerExact gs xs r) emitClock (Nat.le_refl _) coins

def loaded (x : Input) (r : Bank) := input (gatesFor x) (record x).value r

theorem finalExact (x : Input) (r : Bank) :
    finalBank (gatesFor x) (record x).value r = streams x r := by
  rw [finalBank,exactRows]
  rfl

theorem exactStreams (x : Input) (r : Bank) (coins : Bits) :
    run emitter (pack (loaded x r)) coins =
      (true,pack (arena (streams x r))) := by
  have z := machineExact (gatesFor x) (record x).value r coins
  rw [finalExact] at z
  exact z
#print axioms packedLength
#print axioms covered
#print axioms registerExact
#print axioms machineExact
#print axioms finalExact
#print axioms exactStreams
end SatReview.Gen.Hist.VM.Emit

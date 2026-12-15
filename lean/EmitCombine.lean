import EmitDevice
namespace SatReview.Gen.Hist.VM.Emit
open Names Iso Aff Selector Schedule Query Forge
-- A separately clocked consumer may take the emitted streams immediately.
def followed (p : Listing) := connect mainCode.code p
def combined (c : Clock) := together (clockBudget linear) (applyBudget c (capacity linear))

theorem followedRun {p : Listing} {c : Clock} {a b z : Bank}
    (u : Runs mainCode.code a (linear.bound (pack a).length) b)
    (v : Runs p b (c.bound (pack b).length) z) :
    Runs (followed p) a ((combined c).clock.bound (pack a).length) z := by
  have e := monotoneClock c (outputSpace (c:=linear) u)
  exact (u.thenRun (v.grow e)).grow ((combined c).covers _)

def clauseCode := followed fromStreams.code
def clauseClock := (combined streamFee.clock).clock
def clauseDevice := timedDevice clauseCode clauseClock

theorem clauseRun (x : Input) (r : Bank) :
    let a := loaded x r
    Runs clauseCode a (clauseClock.bound (pack a).length) (arena (result x r)) :=
  followedRun (c:=streamFee.clock) (compiled x r) (streamRegister x r)

theorem clauseExact (x : Input) (r : Bank) (coins : Bits) :
    run clauseDevice (pack (loaded x r)) coins =
      (true,pack (arena (result x r))) :=
  timedDeviceRun (clauseRun x r) clauseClock (Nat.le_refl _) coins

theorem clauseDegree : clauseClock.power = 3 ∧ clauseDevice.clock.power = 6 := by
  have z : clauseClock.power = 3 ∧ (tightFee clauseClock).clock.power = 6 := by
    unfold clauseClock
    rw [streamCubic]
    exact ⟨rfl,rfl⟩
  exact z
#print axioms followedRun
#print axioms clauseRun
#print axioms clauseExact
#print axioms clauseDegree
end SatReview.Gen.Hist.VM.Emit

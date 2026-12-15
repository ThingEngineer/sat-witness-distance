import ForgeTransfer
namespace SatReview.Gen.Hist.VM.Forge
open Names Iso Aff Selector Schedule Query
def capacity (c : Clock) := together (together ((Budget.fixed 2).mul Budget.size)
  (Budget.fixed 2)) ((Budget.fixed 4).mul (clockBudget c))

theorem outputSpace {p : Listing} {x y : Bank} {c : Clock}
    (u : Runs p x (c.bound (pack x).length) y) :
    (pack y).length ≤ space c (pack x).length := by
  have h : distance y ≤ distance x+4*c.bound (pack x).length := routeSize u
  rw [distanceEq x] at h
  exact Nat.le_trans (packBound y) h

def makeReady := connect produce.code relocateRows
def setupBill (c : Clock) := together (clockBudget c)
  (applyBudget shiftBudget.clock (capacity c))
def setupClock := (setupBill registerFee.clock).clock

theorem joinCharge {p q : Listing} {x y z : Bank} (c : Clock)
    (u : Runs p x (c.bound (pack x).length) y)
    (v : Runs q y (shiftBudget.clock.bound (pack y).length) z) :
    Runs (connect p q) x ((setupBill c).clock.bound (pack x).length) z := by
  have e := monotoneClock shiftBudget.clock (outputSpace (c:=c) u)
  have k : c.bound (pack x).length + shiftBudget.clock.bound (pack y).length ≤
      (setupBill c).clock.bound (pack x).length :=
    Nat.le_trans (Nat.add_le_add_left e _) ((setupBill c).covers (pack x).length)
  exact (u.thenRun v).grow k

theorem makeReadyOk (x : Input) (r : Bank) :
    let a := arena (dataFor x r)
    Runs makeReady a (setupClock.bound (pack a).length)
      (waiting (compact x) [] (spare r)) := by
  have a := preparedRows x r
  exact joinCharge registerFee.clock a (relocateOk x r)
#print axioms outputSpace
#print axioms joinCharge
#print axioms makeReadyOk
end SatReview.Gen.Hist.VM.Forge

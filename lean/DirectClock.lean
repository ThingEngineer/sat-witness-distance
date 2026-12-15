import DirectCost
namespace SatReview.Gen.Hist.VM.Direct
open Names Iso Aff Selector
open Iso.Budget

def envelopeBudget {f g : Nat → Nat} (s : Budget f) (p : Budget g) (L : Nat) :=
  let t := applyBudget (ranksBudget L).clock p
  let u := (s.add (fixed 1)).power 1
  ((fixed 13).mul u).add ((((fixed 76).mul u).mul t).add ((fixed 26).mul u))

def driverSize (c : Clock) := (Budget.size.add (clockBudget packetClock)).add (clockBudget c)
def driverClock (c : Clock) (L : Nat) :=
  (envelopeBudget (driverSize c) (clockBudget packetClock) L).clock

theorem timed {c : Clock} {L : Nat} {x y b : Bits} {j : Nat}
    (h : Selector.choose L y = false) (l : j ≤ leading x)
    (u : y.length ≤ packetClock.bound x.length) (a : b.length ≤ c.bound x.length) :
    searchTime x.length y.length b.length j (2^leading y) ≤ (driverClock c L).bound x.length := by
  let n := x.length
  let v := packetClock.bound n
  let t := c.bound n
  have i : x.length ≤ n+v+t := Nat.le_trans (Nat.le_add_right n v) (Nat.le_add_right _ _)
  have m : y.length ≤ n+v+t := Nat.le_trans u (Nat.le_trans (Nat.le_add_left _ n) (Nat.le_add_right _ _))
  have r := Nat.le_trans (guarded h) (Nat.le_trans ((ranksBudget L).covers _) (monotoneClock _ u))
  have e := charges i m (Nat.le_trans a (Nat.le_add_left _ (n+v)))
    (Nat.le_trans l (Nat.le_trans (leadingLe x) i)) r
  exact Nat.le_trans e ((envelopeBudget (driverSize c) (clockBudget packetClock) L).covers n)

theorem implementation (c : Clock) (L k : Nat) :
    BranchRuns c L false code k (driverClock c L) answer := by
  constructor
  · intro x j y _ b z e
    exact Nat.le_of_eq (congrArg List.length (untouched y b z e).symm)
  · intro x j y b h l u a
    exact (searchRun x y b j k).weaken (timed h l u a)
#print axioms timed
#print axioms implementation
end SatReview.Gen.Hist.VM.Direct

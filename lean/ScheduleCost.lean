import ScheduleRead
namespace SatReview.Gen.Hist.VM.Schedule
open Names Iso Aff Selector
structure Cost (f : Bits → Nat) where
  clock : Clock
  pays : ∀ y, f y ≤ clock.bound y.length

namespace Cost
variable {f g : Bits → Nat}

def fixed (k : Nat) : Cost (fun _ => k) :=
  ⟨(Budget.fixed k).clock,fun y => (Budget.fixed k).covers y.length⟩

def size : Cost (fun y => y.length) :=
  ⟨Budget.size.clock,fun y => Budget.size.covers y.length⟩

def less (a : Cost f) (h : ∀ y, g y ≤ f y) : Cost g :=
  ⟨a.clock,fun y => Nat.le_trans (h y) (a.pays y)⟩

def add (a : Cost f) (b : Cost g) : Cost (fun y => f y+g y) :=
  let u := (clockBudget a.clock).add (clockBudget b.clock)
  ⟨u.clock,fun y => Nat.le_trans (Nat.add_le_add (a.pays y) (b.pays y)) (u.covers _)⟩

def mul (a : Cost f) (b : Cost g) : Cost (fun y => f y*g y) :=
  let u := (clockBudget a.clock).mul (clockBudget b.clock)
  ⟨u.clock,fun y => Nat.le_trans (Nat.mul_le_mul (a.pays y) (b.pays y)) (u.covers _)⟩

def pow (a : Cost f) (k : Nat) : Cost (fun y => f y^k) :=
  let u := (clockBudget a.clock).power k
  ⟨u.clock,fun y => Nat.le_trans (powBaseLe (a.pays y) k) (u.covers _)⟩

def loop (a : Cost f) (b : Cost g) : Cost (fun y => loopCost (f y) (g y)) :=
  ((((fixed 1).add a).add (fixed 1)).mul b).add (fixed 1)

def linear (a : Cost f) (c : Nat) : Cost (fun y => c*f y+1) :=
  ((fixed c).mul a).add (fixed 1)

def stashFee (a : Cost f) : Cost (fun y => saveTime (f y)) :=
  (fixed 1).add (a.linear 2)

def readFee (a : Cost f) : Cost (fun y => readTime (f y)) :=
  (a.linear 3).add (a.linear 2)

def mulFee (a : Cost f) (b : Cost g) : Cost (fun y => productTime (f y) (g y)) :=
  (b.readFee.loop a).add ((b.add (fixed 1)).add ((a.mul b).linear 2))

def expFee (a : Cost f) (b : Cost (fun y => 2^f y)) : Cost (fun y => expTime (f y)) :=
  (fixed 1).add (((b.linear 3).add (((fixed 2).mul b).linear 2)).loop a)

end Cost
theorem costLoop {f g : Bits → Nat} (a : Cost f) (b : Cost g) (y : Bits) :
    loopCost (f y) (g y) ≤ (a.loop b).clock.bound y.length := (a.loop b).pays y
#print axioms costLoop
end SatReview.Gen.Hist.VM.Schedule

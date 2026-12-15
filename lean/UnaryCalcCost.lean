import NumberedExact
namespace SatReview.Gen.Hist.VM.UnaryCalc
open Names Iso Aff Selector Schedule
structure Args where
  x : Bits
  t : Nat
  i : Nat
def Fits (a : Args) (d : Nat) := a.x.length ≤ d ∧ a.t ≤ d ∧ a.i ≤ d
def head (a : Args) (z : Bits) : Head := ⟨z,Tableau.stem a.x,[],[]⟩
def fields (a : Args) (r : Bank) := tally a.x.length::tally a.t::tally a.i::r
def bank (a : Args) (z : Bits) (n : Nat) (s : Bits) (r : Bank) :=
  mem (UnaryCalc.head a z) n 0 s (fields a r)

structure Fee (f : Args → Nat) where
  clock : Clock
  pays : ∀ y d, Fits y d → f y ≤ clock.bound d

namespace Fee
variable {f g : Args → Nat}

def fixed (k : Nat) : Fee (fun _ => k) :=
  ⟨(Budget.fixed k).clock,fun _ d _ => (Budget.fixed k).covers d⟩

def less (a : Fee f) (h : ∀ y, g y ≤ f y) : Fee g :=
  ⟨a.clock,fun y d h₀ => Nat.le_trans (h y) (a.pays y d h₀)⟩

def add (a : Fee f) (b : Fee g) : Fee (fun y => f y+g y) :=
  let u := (clockBudget a.clock).add (clockBudget b.clock)
  ⟨u.clock,fun y d h₀ => Nat.le_trans (Nat.add_le_add (a.pays y d h₀) (b.pays y d h₀)) (u.covers _)⟩

def mul (a : Fee f) (b : Fee g) : Fee (fun y => f y*g y) :=
  let u := (clockBudget a.clock).mul (clockBudget b.clock)
  ⟨u.clock,fun y d h₀ => Nat.le_trans (Nat.mul_le_mul (a.pays y d h₀) (b.pays y d h₀)) (u.covers _)⟩

def pow (a : Fee f) (k : Nat) : Fee (fun y => f y^k) :=
  let u := (clockBudget a.clock).power k
  ⟨u.clock,fun y d h₀ => Nat.le_trans (powBaseLe (a.pays y d h₀) k) (u.covers _)⟩

def loop (a : Fee f) (b : Fee g) : Fee (fun y => loopCost (f y) (g y)) :=
  ((((fixed 1).add a).add (fixed 1)).mul b).add (fixed 1)

def linear (a : Fee f) (c : Nat) : Fee (fun y => c*f y+1) :=
  ((fixed c).mul a).add (fixed 1)

def stashFee (a : Fee f) : Fee (fun y => Schedule.saveTime (f y)) :=
  (fixed 1).add (a.linear 2)

def readFee (a : Fee f) : Fee (fun y => Schedule.readTime (f y)) :=
  (a.linear 3).add (a.linear 2)

def mulFee (a : Fee f) (b : Fee g) : Fee (fun y => productTime (f y) (g y)) :=
  (b.readFee.loop a).add ((b.add (fixed 1)).add ((a.mul b).linear 2))

end Fee
theorem feeLoop {f g : Args → Nat} (a : Fee f) (b : Fee g) (y : Args) (d : Nat)
    (h : Fits y d) : loopCost (f y) (g y) ≤ (a.loop b).clock.bound d :=
  (a.loop b).pays y d h
#print axioms feeLoop
end SatReview.Gen.Hist.VM.UnaryCalc

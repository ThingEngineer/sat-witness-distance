import GuestClock
namespace SatReview.Gen.Hist.VM
open Names
open Iso Iso.Budget

def runBudget (c : Clock) : Budget (randomTime c) :=
  let t := clockBudget c
  let s2 := timesK 2 Budget.size
  let t2 := timesK 2 t
  let one := fixed 1
  let move := ((s2.add s2).add t2).add t2
  let call := (move.add one).add (t2.add one)
  (counterBudget c).add (((fixed 3).mul t).add (one.add (t2.add call)))

def applyBudget {f : Nat → Nat} (c : Clock) (a : Budget f) :
    Budget (fun s => c.bound (f s)) :=
  (fixed c.factor).mul ((a.add (fixed 1)).power c.power)

def reductionBudget (d c : Clock) :=
  let z := clockBudget d
  z.add (applyBudget (runBudget c).clock (Budget.size.add z))

theorem monotoneClock (c : Clock) {s t : Nat} (l : s ≤ t) :
    c.bound s ≤ c.bound t :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_of_le_left (Nat.succ_le_succ l) _)

-- The transformation itself must run on the same machine, on every input.
def Converts (P : Listing) (k : Nat) (d : Clock) (F : Bits → Bits) :=
  ∀ x, ∃ r, Route P (initial k x) (d.bound x.length) (counting P.length (F x) 0 r)

def Reduces (L K : Language) :=
  ∃ P k d F, Converts P k d F ∧ ∀ x, L x ↔ K (F x)

def Complete (K : Language) := ∀ L, InNP L → Reduces L K

theorem massZeros (k : Nat) : mass (zeros k) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [zeros,mass,List.length_nil,ih]

theorem outputLength {P : Listing} {k : Nat} {d : Clock} {F : Bits → Bits}
    (h : Converts P k d F) (x : Bits) :
    (F x).length ≤ x.length + d.bound x.length := by
  cases h x with
  | intro r u =>
    have a := routeMass u
    unfold counting initial at a
    dsimp only at a
    have z : mass (x::zeros k) = x.length := by rw [mass,massZeros,Nat.add_zero]
    rw [mass,z] at a
    exact Nat.le_trans (Nat.le_add_right _ _) a

theorem composedTime {P : Listing} {k : Nat} {d : Clock} {F : Bits → Bits}
    (h : Converts P k d F) (c : Clock) (x : Bits) :
    d.bound x.length + randomTime c (F x).length ≤ (reductionBudget d c).clock.bound x.length :=
  Nat.le_trans (Nat.add_le_add_left (Nat.le_trans ((runBudget c).covers _)
    (monotoneClock _ (outputLength h x))) _) ((reductionBudget d c).covers _)
#print axioms monotoneClock
#print axioms massZeros
#print axioms outputLength
#print axioms composedTime
end SatReview.Gen.Hist.VM

import LogicalRun
namespace SatReview.Gen.Hist.VM
open Names
open Iso Iso.Budget
def initial (k : Nat) (x : Bits) : Config := ⟨0,x::zeros k⟩

def ceiling (k n ticks : Nat) := (1+(4*n+1) + distance (zeros k)) + 4*ticks
def runtime (k n ticks : Nat) := setup k n + rate (ceiling k n ticks) * ticks

theorem initialLaw {P : Listing} {k ticks t : Nat} {x : Bits} {f : Event}
    (a : Solves P (initial k x) ticks t f) :
    Law (compile k P) ⟨0,x,[]⟩ (runtime k x.length ticks) t f :=
  lawPath (atStart k P x) (compileLaw (D:=ceiling k x.length ticks) k a (Nat.le_refl _))

def clockBudget (b : Clock) : Budget b.bound :=
  (fixed b.factor).mul ((Budget.size.add (fixed 1)).power b.power)

def runtimeBudget {f : Nat → Nat} (k : Nat) (ticks : Budget f) :
    Budget (fun n => runtime k n (f n)) :=
  let s := Budget.size
  let start := ((((fixed 2).mul s).add (fixed 1)).add (fixed (k+1))).add (((fixed 3).mul s).add (fixed 1))
  let d := (((fixed 1).add (((fixed 4).mul s).add (fixed 1))).add
    (fixed (distance (zeros k)))).add ((fixed 4).mul ticks)
  start.add ((((d.add (fixed 2)).add d)).mul ticks)

def machine (P : Listing) (k : Nat) (b : Clock) : Program :=
  ⟨compile k P,(runtimeBudget k (clockBudget b)).clock⟩

theorem clockSound (P : Listing) (k : Nat) (b : Clock) (x : Bits) :
    runtime k x.length (b.bound x.length) ≤ fuel (machine P k b) x :=
  (runtimeBudget k (clockBudget b)).covers _

theorem machineLaw {P : Listing} {k t : Nat} {x : Bits} {f : Event} (b : Clock)
    (a : Solves P (initial k x) (b.bound x.length) t f) :
    Law (machine P k b).code ⟨0,x,[]⟩ (fuel (machine P k b) x) t f :=
  lawGrow (initialLaw a) (clockSound _ _ _ _)
#print axioms initialLaw
#print axioms clockSound
#print axioms machineLaw
end SatReview.Gen.Hist.VM

import SearchCost
namespace SatReview.Gen.Hist.Iso
open Names
-- A polynomial envelope expressed in the same Clock type as the bit machine.
structure Budget (f : Nat → Nat) where
  clock : Clock
  covers : ∀ s, f s ≤ clock.bound s

namespace Budget
variable {f g : Nat → Nat}
def fixed (a : Nat) : Budget (fun _ => a) :=
  ⟨⟨a,0⟩,fun s => atConst (Nat.zero_lt_succ s) a 0⟩

def size : Budget (fun s => s) :=
  ⟨⟨1,1⟩,fun s => atUnit (Nat.le_succ s)⟩

def add (a : Budget f) (b : Budget g) : Budget (fun s => f s + g s) :=
  ⟨⟨a.clock.factor+b.clock.factor,a.clock.power+b.clock.power⟩,fun s =>
    atPlus (atDegree (Nat.zero_lt_succ s) (a.covers s) (Nat.le_add_right _ b.clock.power))
      (atDegree (Nat.zero_lt_succ s) (b.covers s) (Nat.le_add_left _ a.clock.power))⟩

def mul (a : Budget f) (b : Budget g) : Budget (fun s => f s * g s) :=
  ⟨⟨a.clock.factor*b.clock.factor,a.clock.power+b.clock.power⟩,fun s =>
    atTimes (a.covers s) (b.covers s)⟩

def power (a : Budget f) (k : Nat) : Budget (fun s => f s ^ k) :=
  ⟨⟨a.clock.factor^k,a.clock.power*k⟩,fun s => powersAt (a.covers s) k⟩

def sq (a : Budget f) : Budget (fun s => square (f s)) := a.mul a

def cube (a : Budget f) : Budget (fun s => Walsh.triples (f s)) := a.mul a.sq
end Budget

theorem polynomialBound {f : Nat → Nat} (a : Budget f) (s : Nat) :
    f s ≤ a.clock.bound s := a.covers s
#print axioms polynomialBound
end SatReview.Gen.Hist.Iso

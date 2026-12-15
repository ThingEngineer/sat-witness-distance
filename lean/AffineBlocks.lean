import DeterministicDriver
namespace SatReview.Gen.Hist.VM.Aff
open Names Iso
-- A block falls through to the instruction just after its own listing.
def Runs (P : Listing) (x : Bank) (n : Nat) (y : Bank) :=
  Route P ⟨0,x⟩ n ⟨P.length,y⟩

variable {P Q U : Listing} {x y z : Bank} {n m p : Nat}

theorem Runs.grow (u : Runs P x n y) (h : n ≤ m) : Runs P x m y :=
  Route.weaken u h

theorem Runs.atPC (u : Runs P x n y) (l : Includes U p P) :
    Route U ⟨p,x⟩ n ⟨p+P.length,y⟩ := shiftRoute l u

theorem Runs.thenRun (u : Runs P x n y) (v : Runs Q y m z) :
    Runs (connect P Q) x (n+m) z := by
  have l := placed (connect P Q)
  unfold connect at l
  have h := placedParts l
  have b := h.right
  rw [mapLen,Nat.zero_add] at b
  have a := u.atPC (p:=0) h.left
  rw [Nat.zero_add] at a
  unfold Runs connect
  rw [lenCat,mapLen,mapLen]
  exact a.join (v.atPC b)

def push (i : Nat) (v : Bool) : Listing := [.put i v 1]
def discard (i : Nat) : Listing := [.take i 1 1 1]

theorem pushRun (xs : Bank) (b : Bits) (r : Bank) (v : Bool) :
    Runs (push xs.length v) (xs++(b::r)) 1 (xs++((v::b)::r)) :=
  Route.one (Step.put xs b r (show At (push xs.length v) 0 (.put xs.length v 1) from rfl))

theorem discardRun (xs : Bank) (b : Bits) (r : Bank) (v : Bool) :
    Runs (discard xs.length) (xs++((v::b)::r)) 1 (xs++(b::r)) := by
  have a := Step.take xs (v::b) r (show At (discard xs.length) 0 (.take xs.length 1 1 1) from rfl)
  cases v <;> exact Route.one a
#print axioms Runs.grow
#print axioms Runs.atPC
#print axioms Runs.thenRun
#print axioms pushRun
#print axioms discardRun
end SatReview.Gen.Hist.VM.Aff

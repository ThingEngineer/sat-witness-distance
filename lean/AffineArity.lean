import AffineRowLoop
namespace SatReview.Gen.Hist.VM.Aff
open Names Iso
def arityStep := connect (push 8 false) (connect (push 5 false) (scanCode false))
def arityCount := loopBlock 3 arityStep
def addCost (n : Nat) := 1+(1+scanCost n)

theorem arityStepRun (x a b : Bits) (k p j : Nat) (r : Bank) :
    Runs arityStep (cells x a b k [] p 0 j r) (addCost (leading x))
      (cells x a b k [] (leading x+1+p) 0 (j+1) r) := by
  have l := pushRun [x,a,b,tally k,[],tally p,[],[]] (tally j) r false
  have t := pushRun [x,a,b,tally k,[]] (tally p) ([]::[]::tally (j+1)::r) false
  have u := scanRun false x a b k [] (p+1) 0 (j+1) r
  rw [Nat.add_right_comm (leading x) 1]
  exact l.thenRun (t.thenRun u)

theorem arityLoop (x a b : Bits) (k p j : Nat) (r : Bank) :
    Runs arityCount (cells x a b k [] p 0 j r) (loopCost (addCost (leading x)) k)
      (cells x a b 0 [] (p+(leading x+1)*k) 0 (k+j) r) := by
  induction k generalizing p j with
  | zero =>
    rw [Nat.zero_add j]
    exact loopZero arityStep [x,a,b] ([]::tally p::[]::[]::tally j::r)
  | succ k ih =>
    have z := arityStepRun x a b k p j r
    have v := ih (leading x+1+p) (j+1)
    rw [loopTick,Nat.mul_succ,Nat.add_comm ((leading x+1)*k),← Nat.add_assoc p,
      Nat.add_comm p (leading x+1),Nat.succ_add k j]
    exact loopNext [x,a,b] (tally k) ([]::tally p::[]::[]::tally j::r)
      z (spare _ _ _ _ _ _ _ _ _) v

def declareCode := connect (push 3 false)
  (connect (scanCode false) (connect arityCount (writeIndex false)))
def declareCost (n J N : Nat) := 1+(scanCost n+(loopCost (addCost n) J+indexCost N))

theorem declareRun (x a b : Bits) (j : Nat) (r : Bank) :
    let N := vars (leading x) (j+1)
    Runs declareCode (cells x a b j [] 0 0 0 r) (declareCost (leading x) (j+1) N)
      (cells x a b 0 (unaryOut N []) N 0 (j+1) r) := by
  have l := pushRun [x,a,b] (tally j) ([]::[]::[]::[]::[]::r) false
  have z := scanRun false x a b (j+1) [] 0 0 0 r
  have t := arityLoop x a b (j+1) (leading x) 0 r
  rw [← variables] at t
  have u := indexRun false x a b 0 [] (vars (leading x) (j+1)) 0 (j+1) r
  exact l.thenRun (z.thenRun (t.thenRun u))
#print axioms arityStepRun
#print axioms arityLoop
#print axioms declareRun
end SatReview.Gen.Hist.VM.Aff

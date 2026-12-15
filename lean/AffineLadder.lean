import AffineGates
namespace SatReview.Gen.Hist.VM.Aff
open Names Iso
def oneGate := connect (discard 5) (branch gateCode)
def ladderCode := loopBlock 6 oneGate

def gateStep (N : Nat) := 1+(1+gateCost N+1)
def loopCost (t c : Nat) := (1+t+1)*c+1

theorem loopTick (t c : Nat) : loopCost t (c+1) = 1+t+1+loopCost t c := by
  rw [loopCost,loopCost,Nat.mul_succ,Nat.add_comm ((1+t+1)*c),Nat.add_assoc (1+t+1)]

theorem gateStepRun (x a b : Bits) (k : Nat) (y : Bits) (j : Nat) (r : Bank)
    {p i N : Nat} (h : p ≤ N) (e : i ≤ N) :
    Runs oneGate (cells x a b k y (p+1) i j r) (gateStep N)
      (cells x (a.drop 1) b k (gateOut i p (a.getD 0 false) y) p i j r) := by
  have l := discardRun [x,a,b,tally k,y] (tally p) (tally i::[]::tally j::r) false
  have m := gateRun x (a.drop 1) b k y j r (a.getD 0 false) h e
  exact l.thenRun (branchRun (B:=gateCode) (x:=x) (r:=b::tally k::y::tally p::tally i::[]::tally j::r)
    a m (spare _ _ _ _ _ _ _ _ _))

theorem ladderRun (x a b : Bits) (k : Nat) (y : Bits) (j : Nat) (r : Bank)
    (m n N : Nat) (h : m+n ≤ N) :
    Runs ladderCode (cells x a b k y (m+n) n j r) (loopCost (gateStep N) n)
      (cells x (a.drop n) b k (ladder m n a y) m 0 j r) := by
  induction n generalizing a y with
  | zero => exact loopZero oneGate [x,a,b,tally k,y,tally m] ([]::tally j::r)
  | succ n ih =>
    have l := Nat.le_of_succ_le h
    have t := gateStepRun x a b k y j r l (Nat.le_trans (Nat.le_add_left n m) l)
    let u := gateOut n (m+n) (a.getD 0 false) y
    have g := ih (a.drop 1) u l
    rw [dropAfter,Nat.add_comm 1 n] at g
    rw [loopTick]
    exact loopNext [x,a,b,tally k,y,tally (m+n+1)] (tally n) ([]::tally j::r)
      t (spare _ _ _ _ _ _ _ _ _) g
#print axioms loopTick
#print axioms gateStepRun
#print axioms ladderRun
end SatReview.Gen.Hist.VM.Aff

import AffineScan
namespace SatReview.Gen.Hist.VM.Aff
open Names Iso
def beginRow := connect (push 3 false) (connect (discard 5) (branch pinCode))
def rowBlock := connect beginRow (connect (scanCode true) (connect ladderCode (pinCode false)))

def beginCost (N : Nat) := 1+(1+(1+pinCost N+1))
def rowCost (n N : Nat) := beginCost N + (scanCost n + (loopCost (gateStep N) n + pinCost N))

variable (x a b : Bits) (k : Nat) (y : Bits) (j : Nat) (r : Bank)

theorem beginRun {p N : Nat} (h : p ≤ N) :
    Runs beginRow (cells x a b k y (p+1) 0 j r) (beginCost N)
      (cells x (a.drop 1) b (k+1) (pinOut p (a.getD 0 false) y) p 0 j r) := by
  have l := pushRun [x,a,b] (tally k) (y::tally (p+1)::[]::[]::tally j::r) false
  have d := discardRun [x,a,b,tally (k+1),y] (tally p) ([]::[]::tally j::r) false
  have v := pinRun x (a.drop 1) b (k+1) y j r (a.getD 0 false) h 0
  have u := branchRun (B:=pinCode) (x:=x) (r:=b::tally (k+1)::y::tally p::[]::[]::tally j::r)
    a v (spare _ _ _ _ _ _ _ _ _)
  exact l.thenRun (d.thenRun u)

theorem rowRun (m N : Nat) (h : m+leading x ≤ N) :
    Runs rowBlock (cells x a b k y (m+leading x+1) 0 j r) (rowCost (leading x) N)
      (cells x (a.drop (leading x+1)) b (k+1) (rowOut m (leading x) a y) m 0 j r) := by
  let n := leading x
  let v := pinOut (m+n) (a.getD 0 false) y
  let t := a.drop 1
  have l := beginRun x a b k y j r h
  have u := scanRun true x t b (k+1) v 0 (m+n) j r
  have g := ladderRun x (a.drop 1) b (k+1) v j r m n N h
  rw [dropAfter,Nat.add_comm 1 n] at g
  have z := pinRun x (a.drop (n+1)) b (k+1) (ladder m n t v) j r false
    (Nat.le_trans (Nat.le_add_right _ n) h) 0
  exact l.thenRun (u.thenRun (g.thenRun z))
#print axioms beginRun
#print axioms rowRun
end SatReview.Gen.Hist.VM.Aff

import AffineLiteral
namespace SatReview.Gen.Hist.VM.Aff
open Names Iso
def pinCode (v : Bool) :=
  connect (putBit true) (connect (literalCode false false v) (putBit false))

def ruleCode (u v w : Bool) :=
  connect (putBit true) (connect (literalCode true false (!v))
    (connect (literalCode false false (!w))
      (connect (literalCode false true (Iso.advance u v w)) (putBit false))))

def gateCode (u : Bool) :=
  connect (connect (ruleCode u false false) (ruleCode u false true))
    (connect (ruleCode u true false) (ruleCode u true true))

def pinCost (N : Nat) := 1+(literalCost N+1)
def ruleCost (N : Nat) := 1+(literalCost N+(literalCost N+(literalCost N+1)))
def gateCost (N : Nat) :=
  let t := ruleCost N
  t+t+(t+t)

variable {p i N : Nat}
variable (x a b : Bits) (k : Nat) (y : Bits) (j : Nat) (r : Bank)

theorem pinRun (v : Bool) (h : p ≤ N) (i : Nat) :
    Runs (pinCode v) (cells x a b k y p i j r) (pinCost N)
      (cells x a b k (pinOut p v y) p i j r) := by
  let t := tally p::tally i::[]::tally j::r
  have z := literalRun false false v x a b k (true::y) p i j r N h
  have l := bitRun false x a b k (litOut p v (true::y)) t
  exact (bitRun true x a b k y t).thenRun (z.thenRun l)

theorem ruleRun (u v w : Bool) (h : p ≤ N) (e : i ≤ N) :
    Runs (ruleCode u v w) (cells x a b k y p i j r) (ruleCost N)
      (cells x a b k (ruleOut i p u v w y) p i j r) := by
  let t := tally p::tally i::[]::tally j::r
  let x1 := litOut i (!v) (true::y)
  let x2 := litOut p (!w) x1
  let x3 := litOut (p+1) (Iso.advance u v w) x2
  have f := literalRun true false (!v) x a b k (true::y) i p j r N e
  have g := literalRun false false (!w) x a b k x1 p i j r N h
  have l := literalRun false true (Iso.advance u v w) x a b k x2 p i j r N h
  exact (bitRun true x a b k y t).thenRun
    (f.thenRun (g.thenRun (l.thenRun (bitRun false x a b k x3 t))))

theorem gateRun (u : Bool) (h : p ≤ N) (e : i ≤ N) :
    Runs (gateCode u) (cells x a b k y p i j r) (gateCost N)
      (cells x a b k (gateOut i p u y) p i j r) := by
  let y1 := ruleOut i p u false false y
  let y2 := ruleOut i p u false true y1
  let y3 := ruleOut i p u true false y2
  have l := (ruleRun x a b k y j r u false false h e).thenRun (ruleRun x a b k y1 j r u false true h e)
  exact l.thenRun ((ruleRun x a b k y2 j r u true false h e).thenRun
    (ruleRun x a b k y3 j r u true true h e))
#print axioms pinRun
#print axioms ruleRun
#print axioms gateRun
end SatReview.Gen.Hist.VM.Aff

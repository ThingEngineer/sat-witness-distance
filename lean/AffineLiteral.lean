import AffineIndex
namespace SatReview.Gen.Hist.VM.Aff
open Names Iso
def putBit (v : Bool) := push 4 v
def literalCode (s extra v : Bool) :=
  connect (putBit true)
    (connect (if extra then putBit true else []) (connect (writeIndex s) (putBit v)))

def literalCost (N : Nat) := 1+(1+(indexCost N+1))

theorem indexMono {i N : Nat} (h : i ≤ N) : indexCost i ≤ indexCost N :=
  Nat.succ_le_succ (Nat.add_le_add (Nat.succ_le_succ (Nat.mul_le_mul_left 3 h))
    (Nat.succ_le_succ (Nat.mul_le_mul_left 2 h)))

theorem bitRun (v : Bool) (x a b : Bits) (k : Nat) (y : Bits) (r : Bank) :
    Runs (putBit v) (x::a::b::tally k::y::r) 1 (x::a::b::tally k::(v::y)::r) :=
  pushRun [x,a,b,tally k] y r v

def incr (v : Bool) (n : Nat) := if v then n+1 else n

theorem literalRun (s extra v : Bool) (x a b : Bits) (k : Nat) (y : Bits) (n d j : Nat)
    (r : Bank) (N : Nat) (h : n ≤ N) :
    Runs (literalCode s extra v) (slots s x a b k y n d [] j r) (literalCost N)
      (slots s x a b k (litOut (incr extra n) v y) n d [] j r) := by
  let tail := tally (first s n d)::tally (other s n d)::[]::tally j::r
  let z := true::y
  let t := if extra then true::z else z
  have f : Runs (if extra then putBit true else []) (x::a::b::tally k::z::tail) 1
      (x::a::b::tally k::t::tail) := by
    cases extra with
    | false => exact (Route.stay _).weaken (Nat.zero_le _)
    | true => exact bitRun true x a b k z tail
  have l := (indexRun s x a b k t n d j r).grow (indexMono h)
  have u := bitRun v x a b k (unaryOut n t) tail
  have w := (bitRun true x a b k y tail).thenRun (f.thenRun (l.thenRun u))
  cases extra <;> exact w
#print axioms indexMono
#print axioms bitRun
#print axioms literalRun
end SatReview.Gen.Hist.VM.Aff

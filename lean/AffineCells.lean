import AffinePacket
namespace SatReview.Gen.Hist.VM.Aff
open Names Iso
-- Registers are source, hash, suffix, row index, reversed output,
-- variable count, coefficient index, scratch and rows remaining.
def cells (x a b : Bits) (k : Nat) (y : Bits) (p i j : Nat) (r : Bank) : Bank :=
  x::a::b::tally k::y::tally p::tally i::[]::tally j::r

def addr (s : Bool) : Nat := if s then 6 else 5
def first (s : Bool) (n d : Nat) := if s then d else n
def other (s : Bool) (n d : Nat) := if s then n else d

def slots (s : Bool) (x a b : Bits) (k : Nat) (y : Bits) (n d : Nat) (z : Bits)
    (j : Nat) (r : Bank) :=
  x::a::b::tally k::y::tally (first s n d)::tally (other s n d)::z::tally j::r

theorem spare (x a b : Bits) (k : Nat) (y : Bits) (p i j : Nat) (r : Bank) :
    Empty7 (cells x a b k y p i j r) :=
  ⟨x,a,b,tally k,y,tally p,tally i,tally j::r,rfl⟩

variable {P : Listing} {s : Bool} {q u v w : Nat}

theorem increase (h : At P q (.put (addr s) false u))
    (x a b : Bits) (k : Nat) (y : Bits) (n d : Nat) (z : Bits) (j : Nat) (r : Bank) :
    Route P ⟨q,slots s x a b k y n d z j r⟩ 1 ⟨u,slots s x a b k y (n+1) d z j r⟩ := by
  cases s with
  | false => exact push5 h x a b _ y (tally n) _
  | true => exact push6 h x a b _ y _ (tally n) _

theorem decrease (h : At P q (.take (addr s) u v w))
    (x a b : Bits) (k : Nat) (y : Bits) (n d : Nat) (z : Bits) (j : Nat) (r : Bank) :
    Route P ⟨q,slots s x a b k y (n+1) d z j r⟩ 1 ⟨v,slots s x a b k y n d z j r⟩ := by
  cases s with
  | false => exact pull5 h x a b _ y (tally (n+1)) _
  | true => exact pull6 h x a b _ y _ (tally (n+1)) _

theorem exhausted (h : At P q (.take (addr s) u v w))
    (x a b : Bits) (k : Nat) (y : Bits) (d : Nat) (z : Bits) (j : Nat) (r : Bank) :
    Route P ⟨q,slots s x a b k y 0 d z j r⟩ 1 ⟨u,slots s x a b k y 0 d z j r⟩ := by
  cases s with
  | false => exact pull5 h x a b _ y [] _
  | true => exact pull6 h x a b _ y _ [] _
#print axioms spare
#print axioms increase
#print axioms decrease
#print axioms exhausted
end SatReview.Gen.Hist.VM.Aff

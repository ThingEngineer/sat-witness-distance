import TripletLow
namespace SatReview.Gen.Hist.VM.Triplet
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def test (c b a t : Bool) := Forge.fork 2 (fun v => put 2 (v && matchesBit t a b c))
def readT (c b a : Bool) := Forge.fork 3 (test c b a)
def readA (c b : Bool) := Forge.fork 4 (readT c b)
def readB (c : Bool) := Forge.fork 5 (readA c)
def body := Forge.fork 6 readB
def desk (f v : Bool) (x y z s : Bits) (r : Bank) :=
  []::[f]::[v]::x::y::z::s::r
theorem one (d : Nat) (f v t a b c : Bool) (x y z s : Bits) (r : Bank) :
    Forge.Walk d 6 body 1 (desk f v (t::x) (a::y) (b::z) (true::c::s) r)
      (desk f (v && matchesBit t a b c) x y z s r) := by
  let u := v && matchesBit t a b c
  have h := write d [[],[f]] [] (x::y::z::s::r) u
  have l := chooseBit [[],[f]] [] (x::y::z::s::r) v
    (fun w => put 2 (w && matchesBit t a b c)) h
  have m := chooseBit [[],[f],[v]] x (y::z::s::r) t (test c b a) l
  have n := chooseBit [[],[f],[v],t::x] y (z::s::r) a (readT c b) m
  have p := chooseBit [[],[f],[v],t::x,a::y] z (s::r) b (readA c) n
  let q := [[],[f],[v],t::x,a::y,b::z]
  exact once q (c::s) r (chooseBit q s r c readB p)
#print axioms one
end SatReview.Gen.Hist.VM.Triplet

import ResolveScan
namespace SatReview.Gen.Hist.VM.Resolve
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def pair (p q : Bool) := binaryOp or2 9 10 p q
def disjoin (p : Bool) := Forge.fork 10 (pair p)
def startOr := Forge.fork 9 disjoin
theorem startOrOk {d : Nat} (i : Nat) (g c z w t s : Bits) (x y : Wire) (r : Bank)
    (hx : (digitsOf x).length ≤ d) (hy : (digitsOf y).length ≤ d) (hi : (valKey i).length ≤ d) :
    Good d startOr (g::valKey i::c::z::w::[]::t::[]::s::wrap x::wrap y::r) (pushGate (.logic or2 x y i) g::valKey i::c::z::w::[]::t::[]::s::digitsOf x::digitsOf y::r) := by
  have h0 := binaryOk (i:=9) (j:=10) (r:=valKey i::c::z::w::[]::t::[]::s::digitsOf x::digitsOf y::r)
    or2 (x) (y) (i) (g)
    ⟨[valKey i,c,z,w,[],t,[],s],digitsOf y::r,rfl,rfl⟩
    ⟨[valKey i,c,z,w,[],t,[],s,digitsOf x],r,rfl,rfl⟩
    ⟨[],c::z::w::[]::t::[]::s::digitsOf x::digitsOf y::r,rfl,rfl⟩
    (hx) (hy) (hi)
  have p := chooseBit [g,valKey i,c,z,w,[],t,[],s,digitsOf x] (digitsOf y) r y.pos (pair x.pos) h0
  exact chooseBit [g,valKey i,c,z,w,[],t,[],s] (digitsOf x) (wrap y::r) x.pos disjoin p
#print axioms startOrOk
end SatReview.Gen.Hist.VM.Resolve

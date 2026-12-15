import ResolvePair
namespace SatReview.Gen.Hist.VM.Resolve
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def more (p : Bool) := binaryOp or2 9 6 true p
def lastOr := Forge.fork 6 more
theorem lastOrOk {d : Nat} (i : Nat) (g c z w s : Bits) (x : Wire) (r : Bank)
    (hi : (valKey i).length ≤ d) (hx : (digitsOf x).length ≤ d) (hj : (valKey (i+1)).length ≤ d) :
    Good d lastOr (g::valKey (i+1)::c::z::w::[]::wrap x::[]::s::valKey i::[]::r) (pushGate (.logic or2 (plain i) x (i+1)) g::valKey (i+1)::c::z::w::[]::digitsOf x::[]::s::valKey i::[]::r) := by
  have h0 := binaryOk (i:=9) (j:=6) (r:=valKey (i+1)::c::z::w::[]::digitsOf x::[]::s::valKey i::[]::r)
    or2 (plain i) (x) (i+1) (g)
    ⟨[valKey (i+1),c,z,w,[],digitsOf x,[],s],[]::r,rfl,rfl⟩
    ⟨[valKey (i+1),c,z,w,[]],[]::s::valKey i::[]::r,rfl,rfl⟩
    ⟨[],c::z::w::[]::digitsOf x::[]::s::valKey i::[]::r,rfl,rfl⟩
    (hi) (hx) (hj)
  exact chooseBit [g,valKey (i+1),c,z,w,[]] (digitsOf x) ([]::s::valKey i::[]::r) x.pos more h0
#print axioms lastOrOk
end SatReview.Gen.Hist.VM.Resolve

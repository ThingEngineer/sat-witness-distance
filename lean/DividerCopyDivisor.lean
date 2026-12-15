import DividerCopyWidth
namespace SatReview.Gen.Hist.VM.Divider
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial
def CopyDivisor := Start.twin 19 10
theorem CopyDivisorOk {d : Nat} (g i z o u x y q s m b : Bits) (r : Bank)
    (hb : b.length ≤ d) :
    Good d CopyDivisor (g::i::[]::[]::z::o::[]::[]::[]::[]::[]::u::[]::[]::x::y::q::s::m::b::[]::r)
      (g::i::[]::[]::z::o::[]::[]::[]::[]::b::u::[]::[]::x::y::q::s::m::b::[]::r) := by
  have h0 := twinOk (i:=18) (j:=9) (F:=fun U V => i::[]::[]::z::o::[]::[]::[]::[]::V::u::[]::[]::x::y::q::s::m::U::[]::r)
    ⟨fun V => ⟨[i,[],[],z,o,[],[],[],[],V,u,[],[],x,y,q,s,m],[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[i,[],[],z,o,[],[],[],[]],u::[]::[]::x::y::q::s::m::U::[]::r,rfl,fun _ => rfl⟩⟩
    (b) (g) (hb)
  exact h0
#print axioms CopyDivisorOk
end SatReview.Gen.Hist.VM.Divider

import DividerStable
namespace SatReview.Gen.Hist.VM.Divider
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial
def CopyWidth := Start.twin 18 20
theorem CopyWidthOk {d : Nat} (g i z o u x y q s m b : Bits) (r : Bank)
    (hm : m.length ≤ d) :
    Good d CopyWidth (g::i::[]::[]::z::o::[]::[]::[]::[]::[]::u::[]::[]::x::y::q::s::m::b::[]::r)
      (g::i::[]::[]::z::o::[]::[]::[]::[]::[]::u::[]::[]::x::y::q::s::m::b::m::r) := by
  have h0 := twinOk (i:=17) (j:=19) (F:=fun U V => i::[]::[]::z::o::[]::[]::[]::[]::[]::u::[]::[]::x::y::q::s::U::b::V::r)
    ⟨fun V => ⟨[i,[],[],z,o,[],[],[],[],[],u,[],[],x,y,q,s],b::V::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[i,[],[],z,o,[],[],[],[],[],u,[],[],x,y,q,s,U,b],r,rfl,fun _ => rfl⟩⟩
    (m) (g) (hm)
  exact h0
#print axioms CopyWidthOk
end SatReview.Gen.Hist.VM.Divider

import SocketLink
namespace SatReview.Gen.Hist.VM.Socket
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Grove SatReview.Gen.Hist.VM.Canopy SatReview.Gen.Hist.VM.Mask SatReview.Gen.Hist.VM.Roster
def Address := fetch 19 9
theorem AddressOk {d : Nat} (i : Nat) (a : Wire) (g u v m o t c b y w : Bits) (r : Bank)
    (ha : (digitsOf a).length ≤ d) :
    Good d Address (g::valKey i::[]::[]::[]::u::v::m::o::[]::t::[]::[]::[]::c::[]::b::[]::y::packetWord (digitsOf a) w::r)
      (g::valKey i::[]::[]::[]::u::v::m::o::digitsOf a::t::[]::[]::[]::c::[]::b::[]::y::w::r) := by
  have h0 := fetchAt (i:=19) (j:=9) (F:=fun U V => g::valKey i::[]::[]::[]::u::v::m::o::V::t::[]::[]::[]::c::[]::b::[]::y::U::r)
    ⟨fun V => ⟨[g,valKey i,[],[],[],u,v,m,o,V,t,[],[],[],c,[],b,[],y],r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,valKey i,[],[],[],u,v,m,o],t::[]::[]::[]::c::[]::b::[]::y::U::r,rfl,fun _ => rfl⟩⟩ (digitsOf a) (w) (ha)
  exact h0
#print axioms AddressOk
end SatReview.Gen.Hist.VM.Socket

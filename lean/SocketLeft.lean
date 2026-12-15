import SocketAddress
namespace SatReview.Gen.Hist.VM.Socket
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Grove SatReview.Gen.Hist.VM.Canopy SatReview.Gen.Hist.VM.Mask SatReview.Gen.Hist.VM.Roster
def Left := fetch 5 2
theorem LeftOk {d : Nat} (i : Nat) (x : Aux) (a : Wire) (g u v m o : Bits) (r : Bank)
    (hx : short d x) :
    Good d Left (g::valKey i::[]::[]::[]::packetWord (keyA x) u::v::m::o::digitsOf a::r)
      (g::valKey i::keyA x::[]::[]::u::v::m::o::digitsOf a::r) := by
  have h0 := fetchAt (i:=5) (j:=2) (F:=fun U V => g::valKey i::V::[]::[]::U::v::m::o::digitsOf a::r)
    ⟨fun V => ⟨[g,valKey i,V,[],[]],v::m::o::digitsOf a::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,valKey i],[]::[]::U::v::m::o::digitsOf a::r,rfl,fun _ => rfl⟩⟩ (keyA x) (u) (hx)
  exact h0
#print axioms LeftOk
end SatReview.Gen.Hist.VM.Socket

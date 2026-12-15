import SocketLeft
namespace SatReview.Gen.Hist.VM.Socket
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Grove SatReview.Gen.Hist.VM.Canopy SatReview.Gen.Hist.VM.Mask SatReview.Gen.Hist.VM.Roster
def Right := fetch 6 3
theorem RightOk {d : Nat} (i : Nat) (x y : Aux) (a : Wire) (g u v m o : Bits) (r : Bank)
    (hy : short d y) :
    Good d Right (g::valKey i::keyA x::[]::[]::u::packetWord (keyA y) v::m::o::digitsOf a::r)
      (g::valKey i::keyA x::keyA y::[]::u::v::m::o::digitsOf a::r) := by
  have h0 := fetchAt (i:=6) (j:=3) (F:=fun U V => g::valKey i::keyA x::V::[]::u::U::m::o::digitsOf a::r)
    ⟨fun V => ⟨[g,valKey i,keyA x,V,[],u],m::o::digitsOf a::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,valKey i,keyA x],[]::u::U::m::o::digitsOf a::r,rfl,fun _ => rfl⟩⟩ (keyA y) (v) (hy)
  exact h0
#print axioms RightOk
end SatReview.Gen.Hist.VM.Socket

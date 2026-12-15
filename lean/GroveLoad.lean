import GrovePush
namespace SatReview.Gen.Hist.VM.Grove
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial
theorem fetchFirst {d : Nat} (i : Nat) (x : Aux) (hx : short d x)
    (g t v : Bits) (r : Bank) :
    Good d (fetch 5 2) (g::evenKey i::[]::[]::[]::packetWord (keyA x) t::v::r) (g::evenKey i::keyA x::[]::[]::t::v::r) := by
  have h0 := fetchAt (i:=5) (j:=2) (F:=fun U V => g::evenKey i::V::[]::[]::U::v::r)
    ⟨fun V => ⟨[g,evenKey i,V,[],[]],v::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,evenKey i],[]::[]::U::v::r,rfl,fun _ => rfl⟩⟩ (keyA x) (t) (hx)
  exact h0
theorem fetchSecond {d : Nat} (i : Nat) (x y : Aux) (hy : short d y)
    (g u v : Bits) (r : Bank) :
    Good d (fetch 5 3) (g::evenKey i::keyA x::[]::[]::packetWord (keyA y) u::v::r) (g::evenKey i::keyA x::keyA y::[]::u::v::r) := by
  have h0 := fetchAt (i:=5) (j:=3) (F:=fun U V => g::evenKey i::keyA x::V::[]::U::v::r)
    ⟨fun V => ⟨[g,evenKey i,keyA x,V,[]],v::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,evenKey i,keyA x],[]::U::v::r,rfl,fun _ => rfl⟩⟩ (keyA y) (u) (hy)
  exact h0
#print axioms fetchFirst
#print axioms fetchSecond
end SatReview.Gen.Hist.VM.Grove

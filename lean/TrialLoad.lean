import TrialRead
namespace SatReview.Gen.Hist.VM.Trial
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start
theorem loadX {d : Nat} (i c : Nat) (x : Wire) (g z o t u xs ys : Bits) (r : Bank)
    (hx : (digitsOf x).length ≤ d) :
    Good d (fetch 12 3) (g::valKey i::valKey c::[]::z::o::[]::[]::[]::[]::t::u::packetWord (digitsOf x) xs::ys::r) (g::valKey i::valKey c::digitsOf x::z::o::[]::[]::[]::[]::t::u::xs::ys::r) := by
  have h0 := fetchAt (i:=12) (j:=3) (F:=fun U V => g::valKey i::valKey c::V::z::o::[]::[]::[]::[]::t::u::U::ys::r)
    ⟨fun V => ⟨[g,valKey i,valKey c,V,z,o,[],[],[],[],t,u],ys::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,valKey i,valKey c],z::o::[]::[]::[]::[]::t::u::U::ys::r,rfl,fun _ => rfl⟩⟩ (digitsOf x) (xs) (hx)
  exact h0
#print axioms loadX
end SatReview.Gen.Hist.VM.Trial

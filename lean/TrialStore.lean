import TrialLoad
namespace SatReview.Gen.Hist.VM.Trial
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start
theorem storeX {d : Nat} (i c : Nat) (x : Wire) (g z o t u xs ys : Bits) (r : Bank)
    (hx : (digitsOf x).length ≤ d) :
    Good d (spill 3 13 ;; wipe 3) (g::valKey i::valKey c::digitsOf x::z::o::[]::[]::[]::[]::t::u::xs::ys::r) (g::valKey i::valKey c::[]::z::o::[]::[]::[]::[]::t::u::xs::packetWord (digitsOf x) (ys)::r) := by
  have h0 := saveAt (i:=3) (j:=13) (F:=fun U V => g::valKey i::valKey c::U::z::o::[]::[]::[]::[]::t::u::xs::V::r)
    ⟨fun V => ⟨[g,valKey i,valKey c],z::o::[]::[]::[]::[]::t::u::xs::V::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,valKey i,valKey c,U,z,o,[],[],[],[],t,u,xs],r,rfl,fun _ => rfl⟩⟩ (digitsOf x) (ys) (hx)
  have h1 := clearAt [g,valKey i,valKey c] (digitsOf x) (z::o::[]::[]::[]::[]::t::u::xs::packetWord (digitsOf x) (ys)::r) (hx)
  exact h0.next (h1)
#print axioms storeX
end SatReview.Gen.Hist.VM.Trial

import TrialDiscard
namespace SatReview.Gen.Hist.VM.Trial
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start
def Transfer := fetch 11 3 ;; spill 3 12 ;; wipe 3
theorem TransferOk {d : Nat} (x : Wire) (g i z o t xs u m : Bits) (r : Bank)
    (hx : (digitsOf x).length ≤ d) :
    Good d Transfer (g::i::[]::[]::z::o::[]::[]::[]::[]::t::packetWord (digitsOf x) xs::u::[]::m::r)
      (g::i::[]::[]::z::o::[]::[]::[]::[]::t::xs::packetWord (digitsOf x) (u)::[]::m::r) := by
  have h0 := fetchAt (i:=11) (j:=3) (F:=fun U V => g::i::[]::V::z::o::[]::[]::[]::[]::t::U::u::[]::m::r)
    ⟨fun V => ⟨[g,i,[],V,z,o,[],[],[],[],t],u::[]::m::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i,[]],z::o::[]::[]::[]::[]::t::U::u::[]::m::r,rfl,fun _ => rfl⟩⟩ (digitsOf x) (xs) (hx)
  have h1 := saveAt (i:=3) (j:=12) (F:=fun U V => g::i::[]::U::z::o::[]::[]::[]::[]::t::xs::V::[]::m::r)
    ⟨fun V => ⟨[g,i,[]],z::o::[]::[]::[]::[]::t::xs::V::[]::m::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i,[],U,z,o,[],[],[],[],t,xs],[]::m::r,rfl,fun _ => rfl⟩⟩ (digitsOf x) (u) (hx)
  have h2 := clearAt [g,i,[]] (digitsOf x) (z::o::[]::[]::[]::[]::t::xs::packetWord (digitsOf x) (u)::[]::m::r) (hx)
  exact h0.next (h1.next (h2))
#print axioms TransferOk
end SatReview.Gen.Hist.VM.Trial

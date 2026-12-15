import TrialWord
namespace SatReview.Gen.Hist.VM.Trial
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start
def turn := fetch 11 3 ;; spill 3 12 ;; wipe 3 ;; fetch 13 3 ;; spill 3 14 ;; wipe 3
theorem turnOk {d : Nat} (x y : Wire) (g i c z o t xs u ys v : Bits) (r : Bank)
    (hx : (digitsOf x).length ≤ d) (hy : (digitsOf y).length ≤ d) :
    Good d turn (g::i::c::[]::z::o::[]::[]::[]::[]::t::packetWord (digitsOf x) xs::u::packetWord (digitsOf y) ys::v::r)
      (g::i::c::[]::z::o::[]::[]::[]::[]::t::xs::packetWord (digitsOf x) (u)::ys::packetWord (digitsOf y) (v)::r) := by
  have h0 := fetchAt (i:=11) (j:=3) (F:=fun U V => g::i::c::V::z::o::[]::[]::[]::[]::t::U::u::packetWord (digitsOf y) ys::v::r)
    ⟨fun V => ⟨[g,i,c,V,z,o,[],[],[],[],t],u::packetWord (digitsOf y) ys::v::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i,c],z::o::[]::[]::[]::[]::t::U::u::packetWord (digitsOf y) ys::v::r,rfl,fun _ => rfl⟩⟩ (digitsOf x) (xs) (hx)
  have h1 := saveAt (i:=3) (j:=12) (F:=fun U V => g::i::c::U::z::o::[]::[]::[]::[]::t::xs::V::packetWord (digitsOf y) ys::v::r)
    ⟨fun V => ⟨[g,i,c],z::o::[]::[]::[]::[]::t::xs::V::packetWord (digitsOf y) ys::v::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i,c,U,z,o,[],[],[],[],t,xs],packetWord (digitsOf y) ys::v::r,rfl,fun _ => rfl⟩⟩ (digitsOf x) (u) (hx)
  have h2 := clearAt [g,i,c] (digitsOf x) (z::o::[]::[]::[]::[]::t::xs::packetWord (digitsOf x) (u)::packetWord (digitsOf y) ys::v::r) (hx)
  have h3 := fetchAt (i:=13) (j:=3) (F:=fun U V => g::i::c::V::z::o::[]::[]::[]::[]::t::xs::packetWord (digitsOf x) (u)::U::v::r)
    ⟨fun V => ⟨[g,i,c,V,z,o,[],[],[],[],t,xs,packetWord (digitsOf x) (u)],v::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i,c],z::o::[]::[]::[]::[]::t::xs::packetWord (digitsOf x) (u)::U::v::r,rfl,fun _ => rfl⟩⟩ (digitsOf y) (ys) (hy)
  have h4 := saveAt (i:=3) (j:=14) (F:=fun U V => g::i::c::U::z::o::[]::[]::[]::[]::t::xs::packetWord (digitsOf x) (u)::ys::V::r)
    ⟨fun V => ⟨[g,i,c],z::o::[]::[]::[]::[]::t::xs::packetWord (digitsOf x) (u)::ys::V::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i,c,U,z,o,[],[],[],[],t,xs,packetWord (digitsOf x) (u),ys],r,rfl,fun _ => rfl⟩⟩ (digitsOf y) (v) (hy)
  have h5 := clearAt [g,i,c] (digitsOf y) (z::o::[]::[]::[]::[]::t::xs::packetWord (digitsOf x) (u)::ys::packetWord (digitsOf y) (v)::r) (hy)
  exact h0.next (h1.next (h2.next (h3.next (h4.next (h5)))))
#print axioms turnOk
end SatReview.Gen.Hist.VM.Trial

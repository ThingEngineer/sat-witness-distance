import TrialTransfer
namespace SatReview.Gen.Hist.VM.Trial
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start
def Insert := fetch 17 3 ;; spill 3 12 ;; wipe 3 ;; Start.twin 5 2
theorem InsertOk {d : Nat} (x : Wire) (g i z o t u m p q xs : Bits) (r : Bank)
    (hx : (digitsOf x).length ≤ d) (ho : o.length ≤ d) :
    Good d Insert (g::i::[]::[]::z::o::[]::[]::[]::[]::t::[]::u::[]::m::p::q::packetWord (digitsOf x) xs::r)
      (g::i::o::[]::z::o::[]::[]::[]::[]::t::[]::packetWord (digitsOf x) (u)::[]::m::p::q::xs::r) := by
  have h0 := fetchAt (i:=17) (j:=3) (F:=fun U V => g::i::[]::V::z::o::[]::[]::[]::[]::t::[]::u::[]::m::p::q::U::r)
    ⟨fun V => ⟨[g,i,[],V,z,o,[],[],[],[],t,[],u,[],m,p,q],r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i,[]],z::o::[]::[]::[]::[]::t::[]::u::[]::m::p::q::U::r,rfl,fun _ => rfl⟩⟩ (digitsOf x) (xs) (hx)
  have h1 := saveAt (i:=3) (j:=12) (F:=fun U V => g::i::[]::U::z::o::[]::[]::[]::[]::t::[]::V::[]::m::p::q::xs::r)
    ⟨fun V => ⟨[g,i,[]],z::o::[]::[]::[]::[]::t::[]::V::[]::m::p::q::xs::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i,[],U,z,o,[],[],[],[],t,[]],[]::m::p::q::xs::r,rfl,fun _ => rfl⟩⟩ (digitsOf x) (u) (hx)
  have h2 := clearAt [g,i,[]] (digitsOf x) (z::o::[]::[]::[]::[]::t::[]::packetWord (digitsOf x) (u)::[]::m::p::q::xs::r) (hx)
  have h3 := twinOk (i:=4) (j:=1) (F:=fun U V => i::V::[]::z::U::[]::[]::[]::[]::t::[]::packetWord (digitsOf x) (u)::[]::m::p::q::xs::r)
    ⟨fun V => ⟨[i,V,[],z],[]::[]::[]::[]::t::[]::packetWord (digitsOf x) (u)::[]::m::p::q::xs::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[i],[]::z::U::[]::[]::[]::[]::t::[]::packetWord (digitsOf x) (u)::[]::m::p::q::xs::r,rfl,fun _ => rfl⟩⟩
    (o) (g) (ho)
  exact h0.next (h1.next (h2.next (h3)))
#print axioms InsertOk
end SatReview.Gen.Hist.VM.Trial

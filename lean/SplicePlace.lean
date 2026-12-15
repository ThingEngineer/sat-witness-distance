import SpliceTake
namespace SatReview.Gen.Hist.VM.Splice
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial
def Place := fetch 2 8 ;; spill 8 3 ;; wipe 8
theorem PlaceOk {d : Nat} (a b u k t x xs : Bits) (r : Bank)
    (hx : x.length ≤ d) :
    Good d Place (a::b::packetWord x xs::u::[]::[]::k::t::[]::r)
      (a::b::xs::packetWord (x) (u)::[]::[]::k::t::[]::r) := by
  have h0 := fetchAt (i:=2) (j:=8) (F:=fun U V => a::b::U::u::[]::[]::k::t::V::r)
    ⟨fun V => ⟨[a,b],u::[]::[]::k::t::V::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[a,b,U,u,[],[],k,t],r,rfl,fun _ => rfl⟩⟩ (x) (xs) (hx)
  have h1 := saveAt (i:=8) (j:=3) (F:=fun U V => a::b::xs::V::[]::[]::k::t::U::r)
    ⟨fun V => ⟨[a,b,xs,V,[],[],k,t],r,rfl,fun _ => rfl⟩,
     fun U => ⟨[a,b,xs],[]::[]::k::t::U::r,rfl,fun _ => rfl⟩⟩ (x) (u) (hx)
  have h2 := clearAt [a,b,xs,packetWord (x) (u),[],[],k,t] (x) (r) (hx)
  exact h0.next (h1.next (h2))
#print axioms PlaceOk
end SatReview.Gen.Hist.VM.Splice

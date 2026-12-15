import GroveFold
namespace SatReview.Gen.Hist.VM.Grove
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial
def sendBack := eat 6 ;; fetch 6 2 ;; spill 2 5 ;; wipe 2 ;; put 5 true ;; put 7 true
theorem sendBackOk {d : Nat} (x : Nat) (g i u v m s : Bits) (r : Bank)
    (hx : (evenKey x).length ≤ d) :
    Good d sendBack (g::i::[]::[]::[]::u::signal (aux x) v::m::s::r) (g::i::[]::[]::[]::(true::packetWord (evenKey x) (u))::v::(true::m)::s::r) := by
  have h0 := dropBit d [g,i,[],[],[],u] (packetWord (evenKey x) v) (m::s::r) true
  have h1 := fetchAt (i:=6) (j:=2) (F:=fun U V => g::i::V::[]::[]::u::U::m::s::r)
    ⟨fun V => ⟨[g,i,V,[],[],u],m::s::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i],[]::[]::u::U::m::s::r,rfl,fun _ => rfl⟩⟩ (evenKey x) (v) (hx)
  have h2 := saveAt (i:=2) (j:=5) (F:=fun U V => g::i::U::[]::[]::V::v::m::s::r)
    ⟨fun V => ⟨[g,i],[]::[]::V::v::m::s::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i,U,[],[]],v::m::s::r,rfl,fun _ => rfl⟩⟩ (evenKey x) (u) (hx)
  have h3 := clearAt [g,i] (evenKey x) ([]::[]::packetWord (evenKey x) (u)::v::m::s::r) (hx)
  have h4 := write d [g,i,[],[],[]] (packetWord (evenKey x) (u)) (v::m::s::r) true
  have h5 := write d [g,i,[],[],[],(true::packetWord (evenKey x) (u)),v] (m) (s::r) true
  exact h0.next (h1.next (h2.next (h3.next (h4.next (h5)))))
#print axioms sendBackOk
end SatReview.Gen.Hist.VM.Grove

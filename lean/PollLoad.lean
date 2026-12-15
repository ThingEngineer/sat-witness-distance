import BallotSaved
namespace SatReview.Gen.Hist.VM.Poll
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def Load := spill 4 3 ;; fetch 3 0 ;; Start.twin 5 2 ;; fetch 6 1
theorem LoadOk {d : Nat} (p m x w : Bits) (r : Bank)
    (a : p.length ≤ d) (b : m.length ≤ d) (l : x.length ≤ d) :
    Good d Load ([]::[]::[]::[]::p::m::(packetWord x w)::r)
      (p::x::m::[]::p::m::w::r) := by
  have h0 := saveAt (i:=4) (j:=3) (F:=fun U V => []::[]::[]::V::U::m::(packetWord x w)::r)
    ⟨fun V => ⟨[[],[],[],V],m::(packetWord x w)::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[],[]],U::m::(packetWord x w)::r,rfl,fun _ => rfl⟩⟩ (p) ([]) (a)
  have h1 := fetchAt (i:=3) (j:=0) (F:=fun U V => V::[]::[]::U::p::m::(packetWord x w)::r)
    ⟨fun V => ⟨[V,[],[]],p::m::(packetWord x w)::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[],[]::[]::U::p::m::(packetWord x w)::r,rfl,fun _ => rfl⟩⟩ (p) ([]) (a)
  have h2 := twinOk (i:=4) (j:=1) (F:=fun U V => []::V::[]::p::U::(packetWord x w)::r)
    ⟨fun V => ⟨[[],V,[],p],(packetWord x w)::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[]],[]::p::U::(packetWord x w)::r,rfl,fun _ => rfl⟩⟩
    (m) (p) (b)
  have h3 := fetchAt (i:=6) (j:=1) (F:=fun U V => p::V::m::[]::p::m::U::r)
    ⟨fun V => ⟨[p,V,m,[],p,m],r,rfl,fun _ => rfl⟩,
     fun U => ⟨[p],m::[]::p::m::U::r,rfl,fun _ => rfl⟩⟩ (x) (w) (l)
  exact h0.next (h1.next (h2.next (h3)))
#print axioms LoadOk
end SatReview.Gen.Hist.VM.Poll

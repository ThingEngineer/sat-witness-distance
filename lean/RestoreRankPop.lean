import MapRankExact
namespace SatReview.Gen.Hist.VM.RestoreRank
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def Pop := fetch 8 9 ;; Start.twin 8 4 ;; Start.twin 14 10 ;; put 5 false
theorem PopOk {d : Nat} (x q t p : Bits) (r : Bank)
    (l : q.length ≤ d) (m : t.length ≤ d) (n : p.length ≤ d) :
    Good d Pop ([]::x::[]::[]::[]::[]::[]::[]::packetWord q t::[]::[]::[]::[]::[]::p::r)
      ([]::x::[]::[]::t::(false::[])::[]::[]::t::q::p::[]::[]::[]::p::r) := by
  have h0 := fetchAt (i:=8) (j:=9) (F:=fun U V => []::x::[]::[]::[]::[]::[]::[]::U::V::[]::[]::[]::[]::p::r)
    ⟨fun V => ⟨[[],x,[],[],[],[],[],[]],V::[]::[]::[]::[]::p::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],x,[],[],[],[],[],[],U],[]::[]::[]::[]::p::r,rfl,fun _ => rfl⟩⟩ (q) (t) (l)
  have h1 := twinOk (i:=7) (j:=3) (F:=fun U V => x::[]::[]::V::[]::[]::[]::U::q::[]::[]::[]::[]::p::r)
    ⟨fun V => ⟨[x,[],[],V,[],[],[]],q::[]::[]::[]::[]::p::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[x,[],[]],[]::[]::[]::U::q::[]::[]::[]::[]::p::r,rfl,fun _ => rfl⟩⟩
    (t) ([]) (m)
  have h2 := twinOk (i:=13) (j:=9) (F:=fun U V => x::[]::[]::t::[]::[]::[]::t::q::V::[]::[]::[]::U::r)
    ⟨fun V => ⟨[x,[],[],t,[],[],[],t,q,V,[],[],[]],r,rfl,fun _ => rfl⟩,
     fun U => ⟨[x,[],[],t,[],[],[],t,q],[]::[]::[]::U::r,rfl,fun _ => rfl⟩⟩
    (p) ([]) (n)
  have h3 := write d [[],x,[],[],t] ([]) ([]::[]::t::q::p::[]::[]::[]::p::r) false
  exact h0.next (h1.next (h2.next (h3)))
#print axioms PopOk
end SatReview.Gen.Hist.VM.RestoreRank

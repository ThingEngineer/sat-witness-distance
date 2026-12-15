import TripletTest
namespace SatReview.Gen.Hist.VM.Triplet
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def Copy := Start.twin 7 3 ;; Start.twin 8 4 ;; Start.twin 9 5
theorem CopyOk {d : Nat} (f s t a b : Bits) (r : Bank)
    (p : t.length ≤ d) (q : a.length ≤ d) (l : b.length ≤ d) :
    Good d Copy ([]::f::[]::[]::[]::[]::s::t::a::b::r)
      ([]::f::[]::t::a::b::s::t::a::b::r) := by
  have h0 := twinOk (i:=6) (j:=2) (F:=fun U V => f::[]::V::[]::[]::s::U::a::b::r)
    ⟨fun V => ⟨[f,[],V,[],[],s],a::b::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[f,[]],[]::[]::s::U::a::b::r,rfl,fun _ => rfl⟩⟩
    (t) ([]) (p)
  have h1 := twinOk (i:=7) (j:=3) (F:=fun U V => f::[]::t::V::[]::s::t::U::b::r)
    ⟨fun V => ⟨[f,[],t,V,[],s,t],b::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[f,[],t],[]::s::t::U::b::r,rfl,fun _ => rfl⟩⟩
    (a) ([]) (q)
  have h2 := twinOk (i:=8) (j:=4) (F:=fun U V => f::[]::t::a::V::s::t::a::U::r)
    ⟨fun V => ⟨[f,[],t,a,V,s,t,a],r,rfl,fun _ => rfl⟩,
     fun U => ⟨[f,[],t,a],s::t::a::U::r,rfl,fun _ => rfl⟩⟩
    (b) ([]) (l)
  exact h0.next (h1.next (h2))
#print axioms CopyOk
end SatReview.Gen.Hist.VM.Triplet

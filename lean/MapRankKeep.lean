import MapRankIndex
namespace SatReview.Gen.Hist.VM.MapRank
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def KeepCode := spill 4 5 ;; wipe 4 ;; fetch 5 8 ;; Start.twin 10 13
def Keep : Flow.Piece := ⟨KeepCode.code,Forge.price KeepCode⟩
def KeepInput (u f s z q p x b : Bits) (r : Bank) :=
  []::u::f::s::z::[]::[]::[]::[]::q::p::x::b::[]::r
theorem KeepOk (u f s z q p x b : Bits) (r : Bank) :
    Executes Keep (KeepInput u f s z q p x b r)
      ([]::u::f::s::[]::[]::[]::[]::z::q::p::x::b::p::r) := by
  let bank0 := KeepInput u f s z q p x b r
  let d := Flow.mass bank0
  have lenz : z.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenp : p.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  apply Flow.charge (p:=KeepCode)
  have h0 := saveAt (i:=4) (j:=5) (F:=fun U V => []::u::f::s::U::V::[]::[]::[]::q::p::x::b::[]::r)
    ⟨fun V => ⟨[[],u,f,s],V::[]::[]::[]::q::p::x::b::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],u,f,s,U],[]::[]::[]::q::p::x::b::[]::r,rfl,fun _ => rfl⟩⟩ (z) ([]) (lenz)
  have h1 := clearAt [[],u,f,s] (z) (packetWord (z) ([])::[]::[]::[]::q::p::x::b::[]::r) (lenz)
  have h2 := fetchAt (i:=5) (j:=8) (F:=fun U V => []::u::f::s::[]::U::[]::[]::V::q::p::x::b::[]::r)
    ⟨fun V => ⟨[[],u,f,s,[]],[]::[]::V::q::p::x::b::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],u,f,s,[],U,[],[]],q::p::x::b::[]::r,rfl,fun _ => rfl⟩⟩ (z) ([]) (lenz)
  have h3 := twinOk (i:=9) (j:=12) (F:=fun U V => u::f::s::[]::[]::[]::[]::z::q::U::x::b::V::r)
    ⟨fun V => ⟨[u,f,s,[],[],[],[],z,q],x::b::V::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[u,f,s,[],[],[],[],z,q,U,x,b],r,rfl,fun _ => rfl⟩⟩
    (p) ([]) (lenp)
  exact h0.next (h1.next (h2.next (h3)))
#print axioms KeepOk
end SatReview.Gen.Hist.VM.MapRank

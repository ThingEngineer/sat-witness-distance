import MapRankDifference
namespace SatReview.Gen.Hist.VM.MapRank
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def FullCode := spill 3 2 ;; wipe 3 ;; fetch 2 0 ;; spill 10 2 ;; wipe 10 ;; fetch 2 6 ;; wipe 9 ;; wipe 11 ;; wipe 13
def Full : Flow.Piece := ⟨FullCode.code,Forge.price FullCode⟩
def FullInput (u s z q p x m : Bits) (r : Bank) :=
  []::u::[]::s::[]::[]::[]::[]::z::q::p::x::[]::m::r
theorem FullOk (u s z q p x m : Bits) (r : Bank) :
    Executes Full (FullInput u s z q p x m r)
      (s::u::[]::[]::[]::[]::p::[]::z::[]::[]::[]::[]::[]::r) := by
  let bank0 := FullInput u s z q p x m r
  let d := Flow.mass bank0
  have lens : s.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenp : p.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenq : q.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenx : x.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenm : m.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  apply Flow.charge (p:=FullCode)
  have h0 := saveAt (i:=3) (j:=2) (F:=fun U V => []::u::V::U::[]::[]::[]::[]::z::q::p::x::[]::m::r)
    ⟨fun V => ⟨[[],u,V],[]::[]::[]::[]::z::q::p::x::[]::m::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],u],U::[]::[]::[]::[]::z::q::p::x::[]::m::r,rfl,fun _ => rfl⟩⟩ (s) ([]) (lens)
  have h1 := clearAt [[],u,packetWord (s) ([])] (s) ([]::[]::[]::[]::z::q::p::x::[]::m::r) (lens)
  have h2 := fetchAt (i:=2) (j:=0) (F:=fun U V => V::u::U::[]::[]::[]::[]::[]::z::q::p::x::[]::m::r)
    ⟨fun V => ⟨[V,u],[]::[]::[]::[]::[]::z::q::p::x::[]::m::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[],u::U::[]::[]::[]::[]::[]::z::q::p::x::[]::m::r,rfl,fun _ => rfl⟩⟩ (s) ([]) (lens)
  have h3 := saveAt (i:=10) (j:=2) (F:=fun U V => s::u::V::[]::[]::[]::[]::[]::z::q::U::x::[]::m::r)
    ⟨fun V => ⟨[s,u,V,[],[],[],[],[],z,q],x::[]::m::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[s,u],[]::[]::[]::[]::[]::z::q::U::x::[]::m::r,rfl,fun _ => rfl⟩⟩ (p) ([]) (lenp)
  have h4 := clearAt [s,u,packetWord (p) ([]),[],[],[],[],[],z,q] (p) (x::[]::m::r) (lenp)
  have h5 := fetchAt (i:=2) (j:=6) (F:=fun U V => s::u::U::[]::[]::[]::V::[]::z::q::[]::x::[]::m::r)
    ⟨fun V => ⟨[s,u],[]::[]::[]::V::[]::z::q::[]::x::[]::m::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[s,u,U,[],[],[]],[]::z::q::[]::x::[]::m::r,rfl,fun _ => rfl⟩⟩ (p) ([]) (lenp)
  have h6 := clearAt [s,u,[],[],[],[],p,[],z] (q) ([]::x::[]::m::r) (lenq)
  have h7 := clearAt [s,u,[],[],[],[],p,[],z,[],[]] (x) ([]::m::r) (lenx)
  have h8 := clearAt [s,u,[],[],[],[],p,[],z,[],[],[],[]] (m) (r) (lenm)
  exact h0.next (h1.next (h2.next (h3.next (h4.next (h5.next (h6.next (h7.next (h8))))))))
#print axioms FullOk
end SatReview.Gen.Hist.VM.MapRank

import MapRankFull
namespace SatReview.Gen.Hist.VM.MapRank
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def TailCode := wipe 1 ;; wipe 3 ;; wipe 10 ;; spill 9 2 ;; wipe 9 ;; fetch 2 0 ;; spill 11 2 ;; wipe 11 ;; fetch 2 1 ;; spill 13 2 ;; wipe 13 ;; fetch 2 6
def Tail : Flow.Piece := ⟨TailCode.code,Forge.price TailCode⟩
def TailInput (u s z q p x m : Bits) (r : Bank) :=
  []::u::[]::s::[]::[]::[]::[]::z::q::p::x::[]::m::r
theorem TailOk (u s z q p x m : Bits) (r : Bank) :
    Executes Tail (TailInput u s z q p x m r)
      (q::x::[]::[]::[]::[]::m::[]::z::[]::[]::[]::[]::[]::r) := by
  let bank0 := TailInput u s z q p x m r
  let d := Flow.mass bank0
  have lenu : u.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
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
  apply Flow.charge (p:=TailCode)
  have h0 := clearAt [[]] (u) ([]::s::[]::[]::[]::[]::z::q::p::x::[]::m::r) (lenu)
  have h1 := clearAt [[],[],[]] (s) ([]::[]::[]::[]::z::q::p::x::[]::m::r) (lens)
  have h2 := clearAt [[],[],[],[],[],[],[],[],z,q] (p) (x::[]::m::r) (lenp)
  have h3 := saveAt (i:=9) (j:=2) (F:=fun U V => []::[]::V::[]::[]::[]::[]::[]::z::U::[]::x::[]::m::r)
    ⟨fun V => ⟨[[],[],V,[],[],[],[],[],z],[]::x::[]::m::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[]],[]::[]::[]::[]::[]::z::U::[]::x::[]::m::r,rfl,fun _ => rfl⟩⟩ (q) ([]) (lenq)
  have h4 := clearAt [[],[],packetWord (q) ([]),[],[],[],[],[],z] (q) ([]::x::[]::m::r) (lenq)
  have h5 := fetchAt (i:=2) (j:=0) (F:=fun U V => V::[]::U::[]::[]::[]::[]::[]::z::[]::[]::x::[]::m::r)
    ⟨fun V => ⟨[V,[]],[]::[]::[]::[]::[]::z::[]::[]::x::[]::m::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[],[]::U::[]::[]::[]::[]::[]::z::[]::[]::x::[]::m::r,rfl,fun _ => rfl⟩⟩ (q) ([]) (lenq)
  have h6 := saveAt (i:=11) (j:=2) (F:=fun U V => q::[]::V::[]::[]::[]::[]::[]::z::[]::[]::U::[]::m::r)
    ⟨fun V => ⟨[q,[],V,[],[],[],[],[],z,[],[]],[]::m::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[q,[]],[]::[]::[]::[]::[]::z::[]::[]::U::[]::m::r,rfl,fun _ => rfl⟩⟩ (x) ([]) (lenx)
  have h7 := clearAt [q,[],packetWord (x) ([]),[],[],[],[],[],z,[],[]] (x) ([]::m::r) (lenx)
  have h8 := fetchAt (i:=2) (j:=1) (F:=fun U V => q::V::U::[]::[]::[]::[]::[]::z::[]::[]::[]::[]::m::r)
    ⟨fun V => ⟨[q,V],[]::[]::[]::[]::[]::z::[]::[]::[]::[]::m::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[q],U::[]::[]::[]::[]::[]::z::[]::[]::[]::[]::m::r,rfl,fun _ => rfl⟩⟩ (x) ([]) (lenx)
  have h9 := saveAt (i:=13) (j:=2) (F:=fun U V => q::x::V::[]::[]::[]::[]::[]::z::[]::[]::[]::[]::U::r)
    ⟨fun V => ⟨[q,x,V,[],[],[],[],[],z,[],[],[],[]],r,rfl,fun _ => rfl⟩,
     fun U => ⟨[q,x],[]::[]::[]::[]::[]::z::[]::[]::[]::[]::U::r,rfl,fun _ => rfl⟩⟩ (m) ([]) (lenm)
  have h10 := clearAt [q,x,packetWord (m) ([]),[],[],[],[],[],z,[],[],[],[]] (m) (r) (lenm)
  have h11 := fetchAt (i:=2) (j:=6) (F:=fun U V => q::x::U::[]::[]::[]::V::[]::z::[]::[]::[]::[]::[]::r)
    ⟨fun V => ⟨[q,x],[]::[]::[]::V::[]::z::[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[q,x,U,[],[],[]],[]::z::[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩⟩ (m) ([]) (lenm)
  exact h0.next (h1.next (h2.next (h3.next (h4.next (h5.next (h6.next (h7.next (h8.next (h9.next (h10.next (h11)))))))))))
#print axioms TailOk
end SatReview.Gen.Hist.VM.MapRank

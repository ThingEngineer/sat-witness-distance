import MapRankCompare
namespace SatReview.Gen.Hist.VM.MapRank
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def LoadCode := Start.twin 5 12 ;; Start.twin 1 11 ;; spill 1 0 ;; wipe 1
def Load : Flow.Piece := ⟨LoadCode.code,Forge.price LoadCode⟩
def LoadInput (x b t q p : Bits) (r : Bank) :=
  []::x::[]::[]::[]::b::[]::[]::t::q::p::[]::[]::[]::r
theorem LoadOk (x b t q p : Bits) (r : Bank) :
    Executes Load (LoadInput x b t q p r)
      (packetWord (x) ([])::[]::[]::[]::[]::b::[]::[]::t::q::p::x::b::[]::r) := by
  let bank0 := LoadInput x b t q p r
  let d := Flow.mass bank0
  have lenb : b.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenx : x.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  apply Flow.charge (p:=LoadCode)
  have h0 := twinOk (i:=4) (j:=11) (F:=fun U V => x::[]::[]::[]::U::[]::[]::t::q::p::[]::V::[]::r)
    ⟨fun V => ⟨[x,[],[],[]],[]::[]::t::q::p::[]::V::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[x,[],[],[],U,[],[],t,q,p,[]],[]::r,rfl,fun _ => rfl⟩⟩
    (b) ([]) (lenb)
  have h1 := twinOk (i:=0) (j:=10) (F:=fun U V => U::[]::[]::[]::b::[]::[]::t::q::p::V::b::[]::r)
    ⟨fun V => ⟨[],[]::[]::[]::b::[]::[]::t::q::p::V::b::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[U,[],[],[],b,[],[],t,q,p],b::[]::r,rfl,fun _ => rfl⟩⟩
    (x) ([]) (lenx)
  have h2 := saveAt (i:=1) (j:=0) (F:=fun U V => V::U::[]::[]::[]::b::[]::[]::t::q::p::x::b::[]::r)
    ⟨fun V => ⟨[V],[]::[]::[]::b::[]::[]::t::q::p::x::b::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[],U::[]::[]::[]::b::[]::[]::t::q::p::x::b::[]::r,rfl,fun _ => rfl⟩⟩ (x) ([]) (lenx)
  have h3 := clearAt [packetWord (x) ([])] (x) ([]::[]::[]::b::[]::[]::t::q::p::x::b::[]::r) (lenx)
  exact h0.next (h1.next (h2.next (h3)))
#print axioms LoadOk
end SatReview.Gen.Hist.VM.MapRank

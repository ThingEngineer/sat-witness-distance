import MapRankCompareIn
namespace SatReview.Gen.Hist.VM.MapRank
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def LookupInCode := spill 4 1 ;; wipe 4 ;; fetch 1 7 ;; spill 8 1 ;; wipe 8 ;; fetch 1 4
def LookupIn : Flow.Piece := ⟨LookupInCode.code,Forge.price LookupInCode⟩
def LookupInInput (f s i t q p x b : Bits) (r : Bank) :=
  []::[]::f::s::i::[]::[]::[]::t::q::p::x::b::[]::r
theorem LookupInOk (f s i t q p x b : Bits) (r : Bank) :
    Executes LookupIn (LookupInInput f s i t q p x b r)
      ([]::[]::f::s::t::[]::[]::i::[]::q::p::x::b::[]::r) := by
  let bank0 := LookupInInput f s i t q p x b r
  let d := Flow.mass bank0
  have leni : i.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lent : t.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  apply Flow.charge (p:=LookupInCode)
  have h0 := saveAt (i:=4) (j:=1) (F:=fun U V => []::V::f::s::U::[]::[]::[]::t::q::p::x::b::[]::r)
    ⟨fun V => ⟨[[],V,f,s],[]::[]::[]::t::q::p::x::b::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[]],f::s::U::[]::[]::[]::t::q::p::x::b::[]::r,rfl,fun _ => rfl⟩⟩ (i) ([]) (leni)
  have h1 := clearAt [[],packetWord (i) ([]),f,s] (i) ([]::[]::[]::t::q::p::x::b::[]::r) (leni)
  have h2 := fetchAt (i:=1) (j:=7) (F:=fun U V => []::U::f::s::[]::[]::[]::V::t::q::p::x::b::[]::r)
    ⟨fun V => ⟨[[]],f::s::[]::[]::[]::V::t::q::p::x::b::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],U,f,s,[],[],[]],t::q::p::x::b::[]::r,rfl,fun _ => rfl⟩⟩ (i) ([]) (leni)
  have h3 := saveAt (i:=8) (j:=1) (F:=fun U V => []::V::f::s::[]::[]::[]::i::U::q::p::x::b::[]::r)
    ⟨fun V => ⟨[[],V,f,s,[],[],[],i],q::p::x::b::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[]],f::s::[]::[]::[]::i::U::q::p::x::b::[]::r,rfl,fun _ => rfl⟩⟩ (t) ([]) (lent)
  have h4 := clearAt [[],packetWord (t) ([]),f,s,[],[],[],i] (t) (q::p::x::b::[]::r) (lent)
  have h5 := fetchAt (i:=1) (j:=4) (F:=fun U V => []::U::f::s::V::[]::[]::i::[]::q::p::x::b::[]::r)
    ⟨fun V => ⟨[[]],f::s::V::[]::[]::i::[]::q::p::x::b::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],U,f,s],[]::[]::i::[]::q::p::x::b::[]::r,rfl,fun _ => rfl⟩⟩ (t) ([]) (lent)
  exact h0.next (h1.next (h2.next (h3.next (h4.next (h5)))))
#print axioms LookupInOk
end SatReview.Gen.Hist.VM.MapRank

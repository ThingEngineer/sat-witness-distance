import MapRankLoad
namespace SatReview.Gen.Hist.VM.MapRank
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def CompareInCode := spill 1 2 ;; wipe 1 ;; fetch 2 3 ;; spill 3 2 ;; fetch 2 0 ;; Start.twin 9 1
def CompareIn : Flow.Piece := ⟨CompareInCode.code,Forge.price CompareInCode⟩
def CompareInInput (s i t q p x b : Bits) (r : Bank) :=
  []::s::[]::[]::i::[]::[]::[]::t::q::p::x::b::[]::r
theorem CompareInOk (s i t q p x b : Bits) (r : Bank) :
    Executes CompareIn (CompareInInput s i t q p x b r)
      (s::q::[]::s::i::[]::[]::[]::t::q::p::x::b::[]::r) := by
  let bank0 := CompareInInput s i t q p x b r
  let d := Flow.mass bank0
  have lens : s.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenq : q.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  apply Flow.charge (p:=CompareInCode)
  have h0 := saveAt (i:=1) (j:=2) (F:=fun U V => []::U::V::[]::i::[]::[]::[]::t::q::p::x::b::[]::r)
    ⟨fun V => ⟨[[]],V::[]::i::[]::[]::[]::t::q::p::x::b::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],U],[]::i::[]::[]::[]::t::q::p::x::b::[]::r,rfl,fun _ => rfl⟩⟩ (s) ([]) (lens)
  have h1 := clearAt [[]] (s) (packetWord (s) ([])::[]::i::[]::[]::[]::t::q::p::x::b::[]::r) (lens)
  have h2 := fetchAt (i:=2) (j:=3) (F:=fun U V => []::[]::U::V::i::[]::[]::[]::t::q::p::x::b::[]::r)
    ⟨fun V => ⟨[[],[]],V::i::[]::[]::[]::t::q::p::x::b::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[],U],i::[]::[]::[]::t::q::p::x::b::[]::r,rfl,fun _ => rfl⟩⟩ (s) ([]) (lens)
  have h3 := saveAt (i:=3) (j:=2) (F:=fun U V => []::[]::V::U::i::[]::[]::[]::t::q::p::x::b::[]::r)
    ⟨fun V => ⟨[[],[],V],i::[]::[]::[]::t::q::p::x::b::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[]],U::i::[]::[]::[]::t::q::p::x::b::[]::r,rfl,fun _ => rfl⟩⟩ (s) ([]) (lens)
  have h4 := fetchAt (i:=2) (j:=0) (F:=fun U V => V::[]::U::s::i::[]::[]::[]::t::q::p::x::b::[]::r)
    ⟨fun V => ⟨[V,[]],s::i::[]::[]::[]::t::q::p::x::b::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[],[]::U::s::i::[]::[]::[]::t::q::p::x::b::[]::r,rfl,fun _ => rfl⟩⟩ (s) ([]) (lens)
  have h5 := twinOk (i:=8) (j:=0) (F:=fun U V => V::[]::s::i::[]::[]::[]::t::U::p::x::b::[]::r)
    ⟨fun V => ⟨[V,[],s,i,[],[],[],t],p::x::b::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[],[]::s::i::[]::[]::[]::t::U::p::x::b::[]::r,rfl,fun _ => rfl⟩⟩
    (q) (s) (lenq)
  exact h0.next (h1.next (h2.next (h3.next (h4.next (h5)))))
#print axioms CompareInOk
end SatReview.Gen.Hist.VM.MapRank

import ResolveMeaning
namespace SatReview.Gen.Hist.VM.Inspect
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def LoadACode := spill 10 2 ;; wipe 10 ;; fetch 2 0 ;; spill 11 2 ;; wipe 11 ;; fetch 2 1 ;; spill 12 2 ;; wipe 12 ;; fetch 2 4 ;; spill 13 2 ;; wipe 13 ;; fetch 2 5
def LoadA : Flow.Piece := ⟨LoadACode.code,Forge.price LoadACode⟩
def LoadAInput (j g i z o x m f : Bits) (r : Bank) :=
  []::[]::[]::[]::[]::[]::[]::j::[]::[]::g::i::z::o::[]::[]::[]::x::m::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::[]::r
theorem LoadAOk (j g i z o x m f : Bits) (r : Bank) :
    Executes LoadA (LoadAInput j g i z o x m f r)
      (g::i::[]::[]::z::o::[]::j::[]::[]::[]::[]::[]::[]::[]::[]::[]::x::m::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::[]::r) := by
  let bank0 := LoadAInput j g i z o x m f r
  let d := Flow.mass bank0
  have leng : g.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have leni : i.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenz : z.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have leno : o.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  apply Flow.charge (p:=LoadACode)
  have h0 := saveAt (i:=10) (j:=2) (F:=fun U V => []::[]::V::[]::[]::[]::[]::j::[]::[]::U::i::z::o::[]::[]::[]::x::m::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::[]::r)
    ⟨fun V => ⟨[[],[],V,[],[],[],[],j,[],[]],i::z::o::[]::[]::[]::x::m::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[]],[]::[]::[]::[]::j::[]::[]::U::i::z::o::[]::[]::[]::x::m::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::[]::r,rfl,fun _ => rfl⟩⟩ (g) ([]) (leng)
  have h1 := clearAt [[],[],packetWord (g) ([]),[],[],[],[],j,[],[]] (g) (i::z::o::[]::[]::[]::x::m::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::[]::r) (leng)
  have h2 := fetchAt (i:=2) (j:=0) (F:=fun U V => V::[]::U::[]::[]::[]::[]::j::[]::[]::[]::i::z::o::[]::[]::[]::x::m::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::[]::r)
    ⟨fun V => ⟨[V,[]],[]::[]::[]::[]::j::[]::[]::[]::i::z::o::[]::[]::[]::x::m::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[],[]::U::[]::[]::[]::[]::j::[]::[]::[]::i::z::o::[]::[]::[]::x::m::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::[]::r,rfl,fun _ => rfl⟩⟩ (g) ([]) (leng)
  have h3 := saveAt (i:=11) (j:=2) (F:=fun U V => g::[]::V::[]::[]::[]::[]::j::[]::[]::[]::U::z::o::[]::[]::[]::x::m::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::[]::r)
    ⟨fun V => ⟨[g,[],V,[],[],[],[],j,[],[],[]],z::o::[]::[]::[]::x::m::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,[]],[]::[]::[]::[]::j::[]::[]::[]::U::z::o::[]::[]::[]::x::m::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::[]::r,rfl,fun _ => rfl⟩⟩ (i) ([]) (leni)
  have h4 := clearAt [g,[],packetWord (i) ([]),[],[],[],[],j,[],[],[]] (i) (z::o::[]::[]::[]::x::m::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::[]::r) (leni)
  have h5 := fetchAt (i:=2) (j:=1) (F:=fun U V => g::V::U::[]::[]::[]::[]::j::[]::[]::[]::[]::z::o::[]::[]::[]::x::m::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::[]::r)
    ⟨fun V => ⟨[g,V],[]::[]::[]::[]::j::[]::[]::[]::[]::z::o::[]::[]::[]::x::m::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g],U::[]::[]::[]::[]::j::[]::[]::[]::[]::z::o::[]::[]::[]::x::m::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::[]::r,rfl,fun _ => rfl⟩⟩ (i) ([]) (leni)
  have h6 := saveAt (i:=12) (j:=2) (F:=fun U V => g::i::V::[]::[]::[]::[]::j::[]::[]::[]::[]::U::o::[]::[]::[]::x::m::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::[]::r)
    ⟨fun V => ⟨[g,i,V,[],[],[],[],j,[],[],[],[]],o::[]::[]::[]::x::m::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i],[]::[]::[]::[]::j::[]::[]::[]::[]::U::o::[]::[]::[]::x::m::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::[]::r,rfl,fun _ => rfl⟩⟩ (z) ([]) (lenz)
  have h7 := clearAt [g,i,packetWord (z) ([]),[],[],[],[],j,[],[],[],[]] (z) (o::[]::[]::[]::x::m::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::[]::r) (lenz)
  have h8 := fetchAt (i:=2) (j:=4) (F:=fun U V => g::i::U::[]::V::[]::[]::j::[]::[]::[]::[]::[]::o::[]::[]::[]::x::m::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::[]::r)
    ⟨fun V => ⟨[g,i],[]::V::[]::[]::j::[]::[]::[]::[]::[]::o::[]::[]::[]::x::m::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i,U,[]],[]::[]::j::[]::[]::[]::[]::[]::o::[]::[]::[]::x::m::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::[]::r,rfl,fun _ => rfl⟩⟩ (z) ([]) (lenz)
  have h9 := saveAt (i:=13) (j:=2) (F:=fun U V => g::i::V::[]::z::[]::[]::j::[]::[]::[]::[]::[]::U::[]::[]::[]::x::m::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::[]::r)
    ⟨fun V => ⟨[g,i,V,[],z,[],[],j,[],[],[],[],[]],[]::[]::[]::x::m::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i],[]::z::[]::[]::j::[]::[]::[]::[]::[]::U::[]::[]::[]::x::m::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::[]::r,rfl,fun _ => rfl⟩⟩ (o) ([]) (leno)
  have h10 := clearAt [g,i,packetWord (o) ([]),[],z,[],[],j,[],[],[],[],[]] (o) ([]::[]::[]::x::m::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::[]::r) (leno)
  have h11 := fetchAt (i:=2) (j:=5) (F:=fun U V => g::i::U::[]::z::V::[]::j::[]::[]::[]::[]::[]::[]::[]::[]::[]::x::m::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::[]::r)
    ⟨fun V => ⟨[g,i],[]::z::V::[]::j::[]::[]::[]::[]::[]::[]::[]::[]::[]::x::m::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i,U,[],z],[]::j::[]::[]::[]::[]::[]::[]::[]::[]::[]::x::m::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::[]::r,rfl,fun _ => rfl⟩⟩ (o) ([]) (leno)
  exact h0.next (h1.next (h2.next (h3.next (h4.next (h5.next (h6.next (h7.next (h8.next (h9.next (h10.next (h11)))))))))))
#print axioms LoadAOk
end SatReview.Gen.Hist.VM.Inspect

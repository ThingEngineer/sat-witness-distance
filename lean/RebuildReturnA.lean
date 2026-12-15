import RebuildClear
namespace SatReview.Gen.Hist.VM.Rebuild
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def ReturnACode := spill 11 2 ;; wipe 11 ;; fetch 2 17 ;; spill 0 2 ;; wipe 0 ;; fetch 2 10 ;; spill 1 2 ;; wipe 1 ;; fetch 2 11 ;; spill 4 2 ;; wipe 4 ;; fetch 2 12 ;; spill 5 2 ;; wipe 5 ;; fetch 2 13
def ReturnA : Flow.Piece := ⟨ReturnACode.code,Forge.price ReturnACode⟩
def ReturnAInput (g i z o x m j : Bits) (r : Bank) :=
  g::i::[]::[]::z::o::[]::[]::[]::[]::[]::x::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::m::[]::j::r
theorem ReturnAOk (g i z o x m j : Bits) (r : Bank) :
    Executes ReturnA (ReturnAInput g i z o x m j r)
      ([]::[]::[]::[]::[]::[]::[]::[]::[]::[]::g::i::z::o::[]::[]::[]::x::[]::[]::[]::[]::[]::[]::[]::m::[]::j::r) := by
  let bank0 := ReturnAInput g i z o x m j r
  let d := Flow.mass bank0
  have lenx : x.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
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
  apply Flow.charge (p:=ReturnACode)
  have h0 := saveAt (i:=11) (j:=2) (F:=fun U V => g::i::V::[]::z::o::[]::[]::[]::[]::[]::U::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::m::[]::j::r)
    ⟨fun V => ⟨[g,i,V,[],z,o,[],[],[],[],[]],[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::m::[]::j::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i],[]::z::o::[]::[]::[]::[]::[]::U::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::m::[]::j::r,rfl,fun _ => rfl⟩⟩ (x) ([]) (lenx)
  have h1 := clearAt [g,i,packetWord (x) ([]),[],z,o,[],[],[],[],[]] (x) ([]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::m::[]::j::r) (lenx)
  have h2 := fetchAt (i:=2) (j:=17) (F:=fun U V => g::i::U::[]::z::o::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::V::[]::[]::[]::[]::[]::[]::[]::m::[]::j::r)
    ⟨fun V => ⟨[g,i],[]::z::o::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::V::[]::[]::[]::[]::[]::[]::[]::m::[]::j::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i,U,[],z,o,[],[],[],[],[],[],[],[],[],[],[]],[]::[]::[]::[]::[]::[]::[]::m::[]::j::r,rfl,fun _ => rfl⟩⟩ (x) ([]) (lenx)
  have h3 := saveAt (i:=0) (j:=2) (F:=fun U V => U::i::V::[]::z::o::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::x::[]::[]::[]::[]::[]::[]::[]::m::[]::j::r)
    ⟨fun V => ⟨[],i::V::[]::z::o::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::x::[]::[]::[]::[]::[]::[]::[]::m::[]::j::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[U,i],[]::z::o::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::x::[]::[]::[]::[]::[]::[]::[]::m::[]::j::r,rfl,fun _ => rfl⟩⟩ (g) ([]) (leng)
  have h4 := clearAt [] (g) (i::packetWord (g) ([])::[]::z::o::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::x::[]::[]::[]::[]::[]::[]::[]::m::[]::j::r) (leng)
  have h5 := fetchAt (i:=2) (j:=10) (F:=fun U V => []::i::U::[]::z::o::[]::[]::[]::[]::V::[]::[]::[]::[]::[]::[]::x::[]::[]::[]::[]::[]::[]::[]::m::[]::j::r)
    ⟨fun V => ⟨[[],i],[]::z::o::[]::[]::[]::[]::V::[]::[]::[]::[]::[]::[]::x::[]::[]::[]::[]::[]::[]::[]::m::[]::j::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],i,U,[],z,o,[],[],[],[]],[]::[]::[]::[]::[]::[]::x::[]::[]::[]::[]::[]::[]::[]::m::[]::j::r,rfl,fun _ => rfl⟩⟩ (g) ([]) (leng)
  have h6 := saveAt (i:=1) (j:=2) (F:=fun U V => []::U::V::[]::z::o::[]::[]::[]::[]::g::[]::[]::[]::[]::[]::[]::x::[]::[]::[]::[]::[]::[]::[]::m::[]::j::r)
    ⟨fun V => ⟨[[]],V::[]::z::o::[]::[]::[]::[]::g::[]::[]::[]::[]::[]::[]::x::[]::[]::[]::[]::[]::[]::[]::m::[]::j::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],U],[]::z::o::[]::[]::[]::[]::g::[]::[]::[]::[]::[]::[]::x::[]::[]::[]::[]::[]::[]::[]::m::[]::j::r,rfl,fun _ => rfl⟩⟩ (i) ([]) (leni)
  have h7 := clearAt [[]] (i) (packetWord (i) ([])::[]::z::o::[]::[]::[]::[]::g::[]::[]::[]::[]::[]::[]::x::[]::[]::[]::[]::[]::[]::[]::m::[]::j::r) (leni)
  have h8 := fetchAt (i:=2) (j:=11) (F:=fun U V => []::[]::U::[]::z::o::[]::[]::[]::[]::g::V::[]::[]::[]::[]::[]::x::[]::[]::[]::[]::[]::[]::[]::m::[]::j::r)
    ⟨fun V => ⟨[[],[]],[]::z::o::[]::[]::[]::[]::g::V::[]::[]::[]::[]::[]::x::[]::[]::[]::[]::[]::[]::[]::m::[]::j::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[],U,[],z,o,[],[],[],[],g],[]::[]::[]::[]::[]::x::[]::[]::[]::[]::[]::[]::[]::m::[]::j::r,rfl,fun _ => rfl⟩⟩ (i) ([]) (leni)
  have h9 := saveAt (i:=4) (j:=2) (F:=fun U V => []::[]::V::[]::U::o::[]::[]::[]::[]::g::i::[]::[]::[]::[]::[]::x::[]::[]::[]::[]::[]::[]::[]::m::[]::j::r)
    ⟨fun V => ⟨[[],[],V,[]],o::[]::[]::[]::[]::g::i::[]::[]::[]::[]::[]::x::[]::[]::[]::[]::[]::[]::[]::m::[]::j::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[]],[]::U::o::[]::[]::[]::[]::g::i::[]::[]::[]::[]::[]::x::[]::[]::[]::[]::[]::[]::[]::m::[]::j::r,rfl,fun _ => rfl⟩⟩ (z) ([]) (lenz)
  have h10 := clearAt [[],[],packetWord (z) ([]),[]] (z) (o::[]::[]::[]::[]::g::i::[]::[]::[]::[]::[]::x::[]::[]::[]::[]::[]::[]::[]::m::[]::j::r) (lenz)
  have h11 := fetchAt (i:=2) (j:=12) (F:=fun U V => []::[]::U::[]::[]::o::[]::[]::[]::[]::g::i::V::[]::[]::[]::[]::x::[]::[]::[]::[]::[]::[]::[]::m::[]::j::r)
    ⟨fun V => ⟨[[],[]],[]::[]::o::[]::[]::[]::[]::g::i::V::[]::[]::[]::[]::x::[]::[]::[]::[]::[]::[]::[]::m::[]::j::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[],U,[],[],o,[],[],[],[],g,i],[]::[]::[]::[]::x::[]::[]::[]::[]::[]::[]::[]::m::[]::j::r,rfl,fun _ => rfl⟩⟩ (z) ([]) (lenz)
  have h12 := saveAt (i:=5) (j:=2) (F:=fun U V => []::[]::V::[]::[]::U::[]::[]::[]::[]::g::i::z::[]::[]::[]::[]::x::[]::[]::[]::[]::[]::[]::[]::m::[]::j::r)
    ⟨fun V => ⟨[[],[],V,[],[]],[]::[]::[]::[]::g::i::z::[]::[]::[]::[]::x::[]::[]::[]::[]::[]::[]::[]::m::[]::j::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[]],[]::[]::U::[]::[]::[]::[]::g::i::z::[]::[]::[]::[]::x::[]::[]::[]::[]::[]::[]::[]::m::[]::j::r,rfl,fun _ => rfl⟩⟩ (o) ([]) (leno)
  have h13 := clearAt [[],[],packetWord (o) ([]),[],[]] (o) ([]::[]::[]::[]::g::i::z::[]::[]::[]::[]::x::[]::[]::[]::[]::[]::[]::[]::m::[]::j::r) (leno)
  have h14 := fetchAt (i:=2) (j:=13) (F:=fun U V => []::[]::U::[]::[]::[]::[]::[]::[]::[]::g::i::z::V::[]::[]::[]::x::[]::[]::[]::[]::[]::[]::[]::m::[]::j::r)
    ⟨fun V => ⟨[[],[]],[]::[]::[]::[]::[]::[]::[]::g::i::z::V::[]::[]::[]::x::[]::[]::[]::[]::[]::[]::[]::m::[]::j::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[],U,[],[],[],[],[],[],[],g,i,z],[]::[]::[]::x::[]::[]::[]::[]::[]::[]::[]::m::[]::j::r,rfl,fun _ => rfl⟩⟩ (o) ([]) (leno)
  exact h0.next (h1.next (h2.next (h3.next (h4.next (h5.next (h6.next (h7.next (h8.next (h9.next (h10.next (h11.next (h12.next (h13.next (h14))))))))))))))
#print axioms ReturnAOk
end SatReview.Gen.Hist.VM.Rebuild

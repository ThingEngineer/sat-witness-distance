import ReplaySendA
namespace SatReview.Gen.Hist.VM.Replay
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def SendBCode := spill 0 2 ;; wipe 0 ;; fetch 2 10 ;; spill 1 2 ;; wipe 1 ;; fetch 2 11 ;; spill 4 2 ;; wipe 4 ;; fetch 2 12 ;; spill 5 2 ;; wipe 5 ;; fetch 2 13
def SendB : Flow.Piece := ⟨SendBCode.code,Forge.price SendBCode⟩
def SendBInput (g i z o j x m f u : Bits) (r : Bank) :=
  g::i::[]::[]::z::o::[]::j::[]::[]::[]::[]::[]::[]::[]::[]::[]::x::m::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::u::r
theorem SendBOk (g i z o j x m f u : Bits) (r : Bank) :
    Executes SendB (SendBInput g i z o j x m f u r)
      ([]::[]::[]::[]::[]::[]::[]::j::[]::[]::g::i::z::o::[]::[]::[]::x::m::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::u::r) := by
  let bank0 := SendBInput g i z o j x m f u r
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
  apply Flow.charge (p:=SendBCode)
  have h0 := saveAt (i:=0) (j:=2) (F:=fun U V => U::i::V::[]::z::o::[]::j::[]::[]::[]::[]::[]::[]::[]::[]::[]::x::m::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::u::r)
    ⟨fun V => ⟨[],i::V::[]::z::o::[]::j::[]::[]::[]::[]::[]::[]::[]::[]::[]::x::m::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::u::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[U,i],[]::z::o::[]::j::[]::[]::[]::[]::[]::[]::[]::[]::[]::x::m::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::u::r,rfl,fun _ => rfl⟩⟩ (g) ([]) (leng)
  have h1 := clearAt [] (g) (i::packetWord (g) ([])::[]::z::o::[]::j::[]::[]::[]::[]::[]::[]::[]::[]::[]::x::m::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::u::r) (leng)
  have h2 := fetchAt (i:=2) (j:=10) (F:=fun U V => []::i::U::[]::z::o::[]::j::[]::[]::V::[]::[]::[]::[]::[]::[]::x::m::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::u::r)
    ⟨fun V => ⟨[[],i],[]::z::o::[]::j::[]::[]::V::[]::[]::[]::[]::[]::[]::x::m::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::u::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],i,U,[],z,o,[],j,[],[]],[]::[]::[]::[]::[]::[]::x::m::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::u::r,rfl,fun _ => rfl⟩⟩ (g) ([]) (leng)
  have h3 := saveAt (i:=1) (j:=2) (F:=fun U V => []::U::V::[]::z::o::[]::j::[]::[]::g::[]::[]::[]::[]::[]::[]::x::m::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::u::r)
    ⟨fun V => ⟨[[]],V::[]::z::o::[]::j::[]::[]::g::[]::[]::[]::[]::[]::[]::x::m::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::u::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],U],[]::z::o::[]::j::[]::[]::g::[]::[]::[]::[]::[]::[]::x::m::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::u::r,rfl,fun _ => rfl⟩⟩ (i) ([]) (leni)
  have h4 := clearAt [[]] (i) (packetWord (i) ([])::[]::z::o::[]::j::[]::[]::g::[]::[]::[]::[]::[]::[]::x::m::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::u::r) (leni)
  have h5 := fetchAt (i:=2) (j:=11) (F:=fun U V => []::[]::U::[]::z::o::[]::j::[]::[]::g::V::[]::[]::[]::[]::[]::x::m::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::u::r)
    ⟨fun V => ⟨[[],[]],[]::z::o::[]::j::[]::[]::g::V::[]::[]::[]::[]::[]::x::m::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::u::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[],U,[],z,o,[],j,[],[],g],[]::[]::[]::[]::[]::x::m::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::u::r,rfl,fun _ => rfl⟩⟩ (i) ([]) (leni)
  have h6 := saveAt (i:=4) (j:=2) (F:=fun U V => []::[]::V::[]::U::o::[]::j::[]::[]::g::i::[]::[]::[]::[]::[]::x::m::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::u::r)
    ⟨fun V => ⟨[[],[],V,[]],o::[]::j::[]::[]::g::i::[]::[]::[]::[]::[]::x::m::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::u::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[]],[]::U::o::[]::j::[]::[]::g::i::[]::[]::[]::[]::[]::x::m::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::u::r,rfl,fun _ => rfl⟩⟩ (z) ([]) (lenz)
  have h7 := clearAt [[],[],packetWord (z) ([]),[]] (z) (o::[]::j::[]::[]::g::i::[]::[]::[]::[]::[]::x::m::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::u::r) (lenz)
  have h8 := fetchAt (i:=2) (j:=12) (F:=fun U V => []::[]::U::[]::[]::o::[]::j::[]::[]::g::i::V::[]::[]::[]::[]::x::m::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::u::r)
    ⟨fun V => ⟨[[],[]],[]::[]::o::[]::j::[]::[]::g::i::V::[]::[]::[]::[]::x::m::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::u::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[],U,[],[],o,[],j,[],[],g,i],[]::[]::[]::[]::x::m::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::u::r,rfl,fun _ => rfl⟩⟩ (z) ([]) (lenz)
  have h9 := saveAt (i:=5) (j:=2) (F:=fun U V => []::[]::V::[]::[]::U::[]::j::[]::[]::g::i::z::[]::[]::[]::[]::x::m::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::u::r)
    ⟨fun V => ⟨[[],[],V,[],[]],[]::j::[]::[]::g::i::z::[]::[]::[]::[]::x::m::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::u::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[]],[]::[]::U::[]::j::[]::[]::g::i::z::[]::[]::[]::[]::x::m::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::u::r,rfl,fun _ => rfl⟩⟩ (o) ([]) (leno)
  have h10 := clearAt [[],[],packetWord (o) ([]),[],[]] (o) ([]::j::[]::[]::g::i::z::[]::[]::[]::[]::x::m::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::u::r) (leno)
  have h11 := fetchAt (i:=2) (j:=13) (F:=fun U V => []::[]::U::[]::[]::[]::[]::j::[]::[]::g::i::z::V::[]::[]::[]::x::m::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::u::r)
    ⟨fun V => ⟨[[],[]],[]::[]::[]::[]::j::[]::[]::g::i::z::V::[]::[]::[]::x::m::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::u::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[],U,[],[],[],[],j,[],[],g,i,z],[]::[]::[]::x::m::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::u::r,rfl,fun _ => rfl⟩⟩ (o) ([]) (leno)
  exact h0.next (h1.next (h2.next (h3.next (h4.next (h5.next (h6.next (h7.next (h8.next (h9.next (h10.next (h11)))))))))))
#print axioms SendBOk
end SatReview.Gen.Hist.VM.Replay

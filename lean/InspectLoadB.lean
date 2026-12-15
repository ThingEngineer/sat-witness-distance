import InspectLoadA
namespace SatReview.Gen.Hist.VM.Inspect
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def LoadBCode := spill 7 2 ;; wipe 7 ;; fetch 2 15 ;; spill 17 2 ;; wipe 17 ;; fetch 2 11 ;; spill 18 2 ;; wipe 18 ;; fetch 2 14 ;; put 14 true
def LoadB : Flow.Piece := ⟨LoadBCode.code,Forge.price LoadBCode⟩
def LoadBInput (g i z o j x m f : Bits) (r : Bank) :=
  g::i::[]::[]::z::o::[]::j::[]::[]::[]::[]::[]::[]::[]::[]::[]::x::m::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::[]::r
theorem LoadBOk (g i z o j x m f : Bits) (r : Bank) :
    Executes LoadB (LoadBInput g i z o j x m f r)
      (g::i::[]::[]::z::o::[]::[]::[]::[]::[]::x::[]::[]::(true::m)::j::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::[]::r) := by
  let bank0 := LoadBInput g i z o j x m f r
  let d := Flow.mass bank0
  have lenj : j.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenx : x.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenm : m.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  apply Flow.charge (p:=LoadBCode)
  have h0 := saveAt (i:=7) (j:=2) (F:=fun U V => g::i::V::[]::z::o::[]::U::[]::[]::[]::[]::[]::[]::[]::[]::[]::x::m::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::[]::r)
    ⟨fun V => ⟨[g,i,V,[],z,o,[]],[]::[]::[]::[]::[]::[]::[]::[]::[]::x::m::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i],[]::z::o::[]::U::[]::[]::[]::[]::[]::[]::[]::[]::[]::x::m::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::[]::r,rfl,fun _ => rfl⟩⟩ (j) ([]) (lenj)
  have h1 := clearAt [g,i,packetWord (j) ([]),[],z,o,[]] (j) ([]::[]::[]::[]::[]::[]::[]::[]::[]::x::m::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::[]::r) (lenj)
  have h2 := fetchAt (i:=2) (j:=15) (F:=fun U V => g::i::U::[]::z::o::[]::[]::[]::[]::[]::[]::[]::[]::[]::V::[]::x::m::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::[]::r)
    ⟨fun V => ⟨[g,i],[]::z::o::[]::[]::[]::[]::[]::[]::[]::[]::[]::V::[]::x::m::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i,U,[],z,o,[],[],[],[],[],[],[],[],[]],[]::x::m::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::[]::r,rfl,fun _ => rfl⟩⟩ (j) ([]) (lenj)
  have h3 := saveAt (i:=17) (j:=2) (F:=fun U V => g::i::V::[]::z::o::[]::[]::[]::[]::[]::[]::[]::[]::[]::j::[]::U::m::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::[]::r)
    ⟨fun V => ⟨[g,i,V,[],z,o,[],[],[],[],[],[],[],[],[],j,[]],m::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i],[]::z::o::[]::[]::[]::[]::[]::[]::[]::[]::[]::j::[]::U::m::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::[]::r,rfl,fun _ => rfl⟩⟩ (x) ([]) (lenx)
  have h4 := clearAt [g,i,packetWord (x) ([]),[],z,o,[],[],[],[],[],[],[],[],[],j,[]] (x) (m::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::[]::r) (lenx)
  have h5 := fetchAt (i:=2) (j:=11) (F:=fun U V => g::i::U::[]::z::o::[]::[]::[]::[]::[]::V::[]::[]::[]::j::[]::[]::m::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::[]::r)
    ⟨fun V => ⟨[g,i],[]::z::o::[]::[]::[]::[]::[]::V::[]::[]::[]::j::[]::[]::m::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i,U,[],z,o,[],[],[],[],[]],[]::[]::[]::j::[]::[]::m::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::[]::r,rfl,fun _ => rfl⟩⟩ (x) ([]) (lenx)
  have h6 := saveAt (i:=18) (j:=2) (F:=fun U V => g::i::V::[]::z::o::[]::[]::[]::[]::[]::x::[]::[]::[]::j::[]::[]::U::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::[]::r)
    ⟨fun V => ⟨[g,i,V,[],z,o,[],[],[],[],[],x,[],[],[],j,[],[]],[]::[]::[]::[]::[]::[]::[]::[]::[]::f::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i],[]::z::o::[]::[]::[]::[]::[]::x::[]::[]::[]::j::[]::[]::U::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::[]::r,rfl,fun _ => rfl⟩⟩ (m) ([]) (lenm)
  have h7 := clearAt [g,i,packetWord (m) ([]),[],z,o,[],[],[],[],[],x,[],[],[],j,[],[]] (m) ([]::[]::[]::[]::[]::[]::[]::[]::[]::f::[]::r) (lenm)
  have h8 := fetchAt (i:=2) (j:=14) (F:=fun U V => g::i::U::[]::z::o::[]::[]::[]::[]::[]::x::[]::[]::V::j::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::[]::r)
    ⟨fun V => ⟨[g,i],[]::z::o::[]::[]::[]::[]::[]::x::[]::[]::V::j::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i,U,[],z,o,[],[],[],[],[],x,[],[]],j::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::[]::r,rfl,fun _ => rfl⟩⟩ (m) ([]) (lenm)
  have h9 := write d [g,i,[],[],z,o,[],[],[],[],[],x,[],[]] (m) (j::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::[]::r) true
  exact h0.next (h1.next (h2.next (h3.next (h4.next (h5.next (h6.next (h7.next (h8.next (h9)))))))))
#print axioms LoadBOk
end SatReview.Gen.Hist.VM.Inspect

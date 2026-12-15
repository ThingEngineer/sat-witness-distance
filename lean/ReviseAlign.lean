import ReviseMultiply
namespace SatReview.Gen.Hist.VM.Revise
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def AlignCode := spill 24 2 ;; wipe 24 ;; fetch 2 0 ;; spill 25 2 ;; wipe 25 ;; fetch 2 3 ;; spill 4 2 ;; wipe 4 ;; fetch 2 6 ;; spill 5 2 ;; wipe 5 ;; fetch 2 7
def Align : Flow.Piece := ⟨AlignCode.code,Forge.price AlignCode⟩
def AlignInput (c z l w : Bits) (r : Bank) :=
  []::[]::[]::[]::c::z::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::l::w::r
theorem AlignOk (c z l w : Bits) (r : Bank) :
    Executes Align (AlignInput c z l w r)
      (l::[]::[]::w::[]::[]::c::z::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r) := by
  let bank0 := AlignInput c z l w r
  let d := Flow.mass bank0
  have lenl : l.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenw : w.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenc : c.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenz : z.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  apply Flow.charge (p:=AlignCode)
  have h0 := saveAt (i:=24) (j:=2) (F:=fun U V => []::[]::V::[]::c::z::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::U::w::r)
    ⟨fun V => ⟨[[],[],V,[],c,z,[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]],w::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[]],[]::c::z::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::U::w::r,rfl,fun _ => rfl⟩⟩ (l) ([]) (lenl)
  have h1 := clearAt [[],[],packetWord (l) ([]),[],c,z,[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] (l) (w::r) (lenl)
  have h2 := fetchAt (i:=2) (j:=0) (F:=fun U V => V::[]::U::[]::c::z::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::w::r)
    ⟨fun V => ⟨[V,[]],[]::c::z::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::w::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[],[]::U::[]::c::z::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::w::r,rfl,fun _ => rfl⟩⟩ (l) ([]) (lenl)
  have h3 := saveAt (i:=25) (j:=2) (F:=fun U V => l::[]::V::[]::c::z::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::U::r)
    ⟨fun V => ⟨[l,[],V,[],c,z,[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]],r,rfl,fun _ => rfl⟩,
     fun U => ⟨[l,[]],[]::c::z::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::U::r,rfl,fun _ => rfl⟩⟩ (w) ([]) (lenw)
  have h4 := clearAt [l,[],packetWord (w) ([]),[],c,z,[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] (w) (r) (lenw)
  have h5 := fetchAt (i:=2) (j:=3) (F:=fun U V => l::[]::U::V::c::z::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r)
    ⟨fun V => ⟨[l,[]],V::c::z::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[l,[],U],c::z::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩⟩ (w) ([]) (lenw)
  have h6 := saveAt (i:=4) (j:=2) (F:=fun U V => l::[]::V::w::U::z::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r)
    ⟨fun V => ⟨[l,[],V,w],z::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[l,[]],w::U::z::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩⟩ (c) ([]) (lenc)
  have h7 := clearAt [l,[],packetWord (c) ([]),w] (c) (z::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r) (lenc)
  have h8 := fetchAt (i:=2) (j:=6) (F:=fun U V => l::[]::U::w::[]::z::V::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r)
    ⟨fun V => ⟨[l,[]],w::[]::z::V::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[l,[],U,w,[],z],[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩⟩ (c) ([]) (lenc)
  have h9 := saveAt (i:=5) (j:=2) (F:=fun U V => l::[]::V::w::[]::U::c::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r)
    ⟨fun V => ⟨[l,[],V,w,[]],c::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[l,[]],w::[]::U::c::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩⟩ (z) ([]) (lenz)
  have h10 := clearAt [l,[],packetWord (z) ([]),w,[]] (z) (c::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r) (lenz)
  have h11 := fetchAt (i:=2) (j:=7) (F:=fun U V => l::[]::U::w::[]::[]::c::V::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r)
    ⟨fun V => ⟨[l,[]],w::[]::[]::c::V::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[l,[],U,w,[],[],c],[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩⟩ (z) ([]) (lenz)
  exact h0.next (h1.next (h2.next (h3.next (h4.next (h5.next (h6.next (h7.next (h8.next (h9.next (h10.next (h11)))))))))))
#print axioms AlignOk
end SatReview.Gen.Hist.VM.Revise

import AttemptPieces
namespace SatReview.Gen.Hist.VM.Attempt
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def KeepCode := spill 2 6 ;; wipe 2 ;; fetch 6 7 ;; spill 4 6 ;; wipe 4 ;; fetch 6 8 ;; spill 9 6 ;; fetch 6 0
def Keep : Flow.Piece := ⟨KeepCode.code,Forge.price KeepCode⟩
def KeepInput (b w a x : Bits) (r : Bank) :=
  []::[]::b::[]::w::a::[]::[]::[]::x::r
theorem KeepOk (b w a x : Bits) (r : Bank) :
    Executes Keep (KeepInput b w a x r)
      (x::[]::[]::[]::[]::a::[]::b::w::x::r) := by
  let bank0 := KeepInput b w a x r
  let d := Flow.mass bank0
  have lenb : b.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenw : w.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenx : x.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  apply Flow.charge (p:=KeepCode)
  have h0 := saveAt (i:=2) (j:=6) (F:=fun U V => []::[]::U::[]::w::a::V::[]::[]::x::r)
    ⟨fun V => ⟨[[],[]],[]::w::a::V::[]::[]::x::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[],U,[],w,a],[]::[]::x::r,rfl,fun _ => rfl⟩⟩ (b) ([]) (lenb)
  have h1 := clearAt [[],[]] (b) ([]::w::a::packetWord (b) ([])::[]::[]::x::r) (lenb)
  have h2 := fetchAt (i:=6) (j:=7) (F:=fun U V => []::[]::[]::[]::w::a::U::V::[]::x::r)
    ⟨fun V => ⟨[[],[],[],[],w,a],V::[]::x::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[],[],[],w,a,U],[]::x::r,rfl,fun _ => rfl⟩⟩ (b) ([]) (lenb)
  have h3 := saveAt (i:=4) (j:=6) (F:=fun U V => []::[]::[]::[]::U::a::V::b::[]::x::r)
    ⟨fun V => ⟨[[],[],[],[]],a::V::b::[]::x::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[],[],[],U,a],b::[]::x::r,rfl,fun _ => rfl⟩⟩ (w) ([]) (lenw)
  have h4 := clearAt [[],[],[],[]] (w) (a::packetWord (w) ([])::b::[]::x::r) (lenw)
  have h5 := fetchAt (i:=6) (j:=8) (F:=fun U V => []::[]::[]::[]::[]::a::U::b::V::x::r)
    ⟨fun V => ⟨[[],[],[],[],[],a],b::V::x::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[],[],[],[],a,U,b],x::r,rfl,fun _ => rfl⟩⟩ (w) ([]) (lenw)
  have h6 := saveAt (i:=9) (j:=6) (F:=fun U V => []::[]::[]::[]::[]::a::V::b::w::U::r)
    ⟨fun V => ⟨[[],[],[],[],[],a,V,b,w],r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[],[],[],[],a],b::w::U::r,rfl,fun _ => rfl⟩⟩ (x) ([]) (lenx)
  have h7 := fetchAt (i:=6) (j:=0) (F:=fun U V => V::[]::[]::[]::[]::a::U::b::w::x::r)
    ⟨fun V => ⟨[V,[],[],[],[],a],b::w::x::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[],[]::[]::[]::[]::a::U::b::w::x::r,rfl,fun _ => rfl⟩⟩ (x) ([]) (lenx)
  exact h0.next (h1.next (h2.next (h3.next (h4.next (h5.next (h6.next (h7)))))))
#print axioms KeepOk
end SatReview.Gen.Hist.VM.Attempt

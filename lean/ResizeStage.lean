import ResizeCopies
namespace SatReview.Gen.Hist.VM.Resize
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def StageCode := spill 2 6 ;; wipe 2 ;; fetch 6 4 ;; spill 17 6 ;; wipe 17 ;; fetch 6 2
def Stage : Flow.Piece := ⟨StageCode.code,Forge.price StageCode⟩
def StageInput (x t j b : Bits) (r : Bank) :=
  x::[]::t::[]::[]::[]::[]::j::[]::[]::[]::[]::[]::[]::[]::[]::[]::b::r
theorem StageOk (x t j b : Bits) (r : Bank) :
    Executes Stage (StageInput x t j b r)
      (x::[]::b::[]::t::[]::[]::j::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r) := by
  let bank0 := StageInput x t j b r
  let d := Flow.mass bank0
  have lent : t.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenb : b.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  apply Flow.charge (p:=StageCode)
  have h0 := saveAt (i:=2) (j:=6) (F:=fun U V => x::[]::U::[]::[]::[]::V::j::[]::[]::[]::[]::[]::[]::[]::[]::[]::b::r)
    ⟨fun V => ⟨[x,[]],[]::[]::[]::V::j::[]::[]::[]::[]::[]::[]::[]::[]::[]::b::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[x,[],U,[],[],[]],j::[]::[]::[]::[]::[]::[]::[]::[]::[]::b::r,rfl,fun _ => rfl⟩⟩ (t) ([]) (lent)
  have h1 := clearAt [x,[]] (t) ([]::[]::[]::packetWord (t) ([])::j::[]::[]::[]::[]::[]::[]::[]::[]::[]::b::r) (lent)
  have h2 := fetchAt (i:=6) (j:=4) (F:=fun U V => x::[]::[]::[]::V::[]::U::j::[]::[]::[]::[]::[]::[]::[]::[]::[]::b::r)
    ⟨fun V => ⟨[x,[],[],[],V,[]],j::[]::[]::[]::[]::[]::[]::[]::[]::[]::b::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[x,[],[],[]],[]::U::j::[]::[]::[]::[]::[]::[]::[]::[]::[]::b::r,rfl,fun _ => rfl⟩⟩ (t) ([]) (lent)
  have h3 := saveAt (i:=17) (j:=6) (F:=fun U V => x::[]::[]::[]::t::[]::V::j::[]::[]::[]::[]::[]::[]::[]::[]::[]::U::r)
    ⟨fun V => ⟨[x,[],[],[],t,[],V,j,[],[],[],[],[],[],[],[],[]],r,rfl,fun _ => rfl⟩,
     fun U => ⟨[x,[],[],[],t,[]],j::[]::[]::[]::[]::[]::[]::[]::[]::[]::U::r,rfl,fun _ => rfl⟩⟩ (b) ([]) (lenb)
  have h4 := clearAt [x,[],[],[],t,[],packetWord (b) ([]),j,[],[],[],[],[],[],[],[],[]] (b) (r) (lenb)
  have h5 := fetchAt (i:=6) (j:=2) (F:=fun U V => x::[]::V::[]::t::[]::U::j::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r)
    ⟨fun V => ⟨[x,[],V,[],t,[]],j::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[x,[]],[]::t::[]::U::j::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩⟩ (b) ([]) (lenb)
  exact h0.next (h1.next (h2.next (h3.next (h4.next (h5)))))
#print axioms StageOk
end SatReview.Gen.Hist.VM.Resize

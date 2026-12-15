import AttemptKeep
namespace SatReview.Gen.Hist.VM.Attempt
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def AlignCode := spill 2 6 ;; wipe 2 ;; fetch 6 4 ;; spill 5 6 ;; wipe 5 ;; fetch 6 2
def Align : Flow.Piece := ⟨AlignCode.code,Forge.price AlignCode⟩
def AlignInput (x t a : Bits) (r : Bank) :=
  x::[]::t::[]::[]::a::[]::r
theorem AlignOk (x t a : Bits) (r : Bank) :
    Executes Align (AlignInput x t a r)
      (x::[]::a::[]::t::[]::[]::r) := by
  let bank0 := AlignInput x t a r
  let d := Flow.mass bank0
  have lent : t.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lena : a.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  apply Flow.charge (p:=AlignCode)
  have h0 := saveAt (i:=2) (j:=6) (F:=fun U V => x::[]::U::[]::[]::a::V::r)
    ⟨fun V => ⟨[x,[]],[]::[]::a::V::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[x,[],U,[],[],a],r,rfl,fun _ => rfl⟩⟩ (t) ([]) (lent)
  have h1 := clearAt [x,[]] (t) ([]::[]::a::packetWord (t) ([])::r) (lent)
  have h2 := fetchAt (i:=6) (j:=4) (F:=fun U V => x::[]::[]::[]::V::a::U::r)
    ⟨fun V => ⟨[x,[],[],[],V,a],r,rfl,fun _ => rfl⟩,
     fun U => ⟨[x,[],[],[]],a::U::r,rfl,fun _ => rfl⟩⟩ (t) ([]) (lent)
  have h3 := saveAt (i:=5) (j:=6) (F:=fun U V => x::[]::[]::[]::t::U::V::r)
    ⟨fun V => ⟨[x,[],[],[],t],V::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[x,[],[],[],t,U],r,rfl,fun _ => rfl⟩⟩ (a) ([]) (lena)
  have h4 := clearAt [x,[],[],[],t] (a) (packetWord (a) ([])::r) (lena)
  have h5 := fetchAt (i:=6) (j:=2) (F:=fun U V => x::[]::V::[]::t::[]::U::r)
    ⟨fun V => ⟨[x,[],V,[],t,[]],r,rfl,fun _ => rfl⟩,
     fun U => ⟨[x,[]],[]::t::[]::U::r,rfl,fun _ => rfl⟩⟩ (a) ([]) (lena)
  exact h0.next (h1.next (h2.next (h3.next (h4.next (h5)))))
#print axioms AlignOk
end SatReview.Gen.Hist.VM.Attempt

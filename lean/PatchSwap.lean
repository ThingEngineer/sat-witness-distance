import PatchSave
namespace SatReview.Gen.Hist.VM.Patch
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def SwapCode := spill 1 2 ;; wipe 1 ;; fetch 2 5 ;; spill 4 2 ;; wipe 4 ;; fetch 2 0
def Swap : Flow.Piece := ⟨SwapCode.code,Forge.price SwapCode⟩
def SwapInput (y x : Bits) (r : Bank) :=
  []::y::[]::[]::x::[]::r
theorem SwapOk (y x : Bits) (r : Bank) :
    Executes Swap (SwapInput y x r)
      (x::[]::[]::[]::[]::y::r) := by
  let bank0 := SwapInput y x r
  let d := Flow.mass bank0
  have leny : y.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenx : x.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  apply Flow.charge (p:=SwapCode)
  have h0 := saveAt (i:=1) (j:=2) (F:=fun U V => []::U::V::[]::x::[]::r)
    ⟨fun V => ⟨[[]],V::[]::x::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],U],[]::x::[]::r,rfl,fun _ => rfl⟩⟩ (y) ([]) (leny)
  have h1 := clearAt [[]] (y) (packetWord (y) ([])::[]::x::[]::r) (leny)
  have h2 := fetchAt (i:=2) (j:=5) (F:=fun U V => []::[]::U::[]::x::V::r)
    ⟨fun V => ⟨[[],[]],[]::x::V::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[],U,[],x],r,rfl,fun _ => rfl⟩⟩ (y) ([]) (leny)
  have h3 := saveAt (i:=4) (j:=2) (F:=fun U V => []::[]::V::[]::U::y::r)
    ⟨fun V => ⟨[[],[],V,[]],y::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[]],[]::U::y::r,rfl,fun _ => rfl⟩⟩ (x) ([]) (lenx)
  have h4 := clearAt [[],[],packetWord (x) ([]),[]] (x) (y::r) (lenx)
  have h5 := fetchAt (i:=2) (j:=0) (F:=fun U V => V::[]::U::[]::[]::y::r)
    ⟨fun V => ⟨[V,[]],[]::[]::y::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[],[]::U::[]::[]::y::r,rfl,fun _ => rfl⟩⟩ (x) ([]) (lenx)
  exact h0.next (h1.next (h2.next (h3.next (h4.next (h5)))))
#print axioms SwapOk
end SatReview.Gen.Hist.VM.Patch

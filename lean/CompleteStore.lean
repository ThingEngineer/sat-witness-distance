import CompleteArrange
namespace SatReview.Gen.Hist.VM.Complete
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def StoreCode := spill 4 2 ;; wipe 4 ;; fetch 2 0
def Store : Flow.Piece := ⟨StoreCode.code,Forge.price StoreCode⟩
def StoreInput (g : Bits) (r : Bank) :=
  []::[]::[]::[]::g::[]::[]::[]::[]::[]::[]::[]::[]::[]::r
theorem StoreOk (g : Bits) (r : Bank) :
    Executes Store (StoreInput g r)
      (g::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r) := by
  let bank0 := StoreInput g r
  let d := Flow.mass bank0
  have leng : g.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  apply Flow.charge (p:=StoreCode)
  have h0 := saveAt (i:=4) (j:=2) (F:=fun U V => []::[]::V::[]::U::[]::[]::[]::[]::[]::[]::[]::[]::[]::r)
    ⟨fun V => ⟨[[],[],V,[]],[]::[]::[]::[]::[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[]],[]::U::[]::[]::[]::[]::[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩⟩ (g) ([]) (leng)
  have h1 := clearAt [[],[],packetWord (g) ([]),[]] (g) ([]::[]::[]::[]::[]::[]::[]::[]::[]::r) (leng)
  have h2 := fetchAt (i:=2) (j:=0) (F:=fun U V => V::[]::U::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r)
    ⟨fun V => ⟨[V,[]],[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[],[]::U::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩⟩ (g) ([]) (leng)
  exact h0.next (h1.next (h2))
#print axioms StoreOk
end SatReview.Gen.Hist.VM.Complete

import YieldWordShape
namespace SatReview.Gen.Hist.VM.YieldWord
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def PackCode := wipe 2 ;; spill 1 2 ;; wipe 1 ;; fetch 2 0
def Pack : Flow.Piece := ⟨PackCode.code,Forge.price PackCode⟩
def PackInput (w y : Bits) (r : Bank) :=
  []::w::y::r
theorem PackOk (w y : Bits) (r : Bank) :
    Executes Pack (PackInput w y r)
      (w::[]::[]::r) := by
  let bank0 := PackInput w y r
  let d := Flow.mass bank0
  have leny : y.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenw : w.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  apply Flow.charge (p:=PackCode)
  have h0 := clearAt [[],w] (y) (r) (leny)
  have h1 := saveAt (i:=1) (j:=2) (F:=fun U V => []::U::V::r)
    ⟨fun V => ⟨[[]],V::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],U],r,rfl,fun _ => rfl⟩⟩ (w) ([]) (lenw)
  have h2 := clearAt [[]] (w) (packetWord (w) ([])::r) (lenw)
  have h3 := fetchAt (i:=2) (j:=0) (F:=fun U V => V::[]::U::r)
    ⟨fun V => ⟨[V,[]],r,rfl,fun _ => rfl⟩,
     fun U => ⟨[],[]::U::r,rfl,fun _ => rfl⟩⟩ (w) ([]) (lenw)
  exact h0.next (h1.next (h2.next (h3)))
#print axioms PackOk
end SatReview.Gen.Hist.VM.YieldWord

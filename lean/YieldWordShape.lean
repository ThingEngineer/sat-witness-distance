import YieldWordRead
namespace SatReview.Gen.Hist.VM.YieldWord
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def ShapeCode := spill 21 4 ;; wipe 21 ;; fetch 4 2
def Shape : Flow.Piece := ⟨ShapeCode.code,Forge.price ShapeCode⟩
def ShapeInput (w y : Bits) (r : Bank) :=
  []::w::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::y::r
theorem ShapeOk (w y : Bits) (r : Bank) :
    Executes Shape (ShapeInput w y r)
      ([]::w::y::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r) := by
  let bank0 := ShapeInput w y r
  let d := Flow.mass bank0
  have leny : y.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  apply Flow.charge (p:=ShapeCode)
  have h0 := saveAt (i:=21) (j:=4) (F:=fun U V => []::w::[]::[]::V::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::U::r)
    ⟨fun V => ⟨[[],w,[],[],V,[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]],r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],w,[],[]],[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::U::r,rfl,fun _ => rfl⟩⟩ (y) ([]) (leny)
  have h1 := clearAt [[],w,[],[],packetWord (y) ([]),[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] (y) (r) (leny)
  have h2 := fetchAt (i:=4) (j:=2) (F:=fun U V => []::w::V::[]::U::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r)
    ⟨fun V => ⟨[[],w,V,[]],[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],w],[]::U::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩⟩ (y) ([]) (leny)
  exact h0.next (h1.next (h2))
#print axioms ShapeOk
end SatReview.Gen.Hist.VM.YieldWord

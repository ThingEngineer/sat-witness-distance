import ForwardRestore
namespace SatReview.Gen.Hist.VM.Forward
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def OwnersCode := Start.twin 11 15
def Owners : Flow.Piece := ⟨OwnersCode.code,Forge.price OwnersCode⟩
def OwnersInput (s o t : Bits) (r : Bank) :=
  []::[]::[]::[]::s::[]::[]::[]::[]::[]::[]::o::[]::[]::t::[]::r
theorem OwnersOk (s o t : Bits) (r : Bank) :
    Executes Owners (OwnersInput s o t r)
      ([]::[]::[]::[]::s::[]::[]::[]::[]::[]::[]::o::[]::[]::t::o::r) := by
  let bank0 := OwnersInput s o t r
  let d := Flow.mass bank0
  have leno : o.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  apply Flow.charge (p:=OwnersCode)
  have h0 := twinOk (i:=10) (j:=14) (F:=fun U V => []::[]::[]::s::[]::[]::[]::[]::[]::[]::U::[]::[]::t::V::r)
    ⟨fun V => ⟨[[],[],[],s,[],[],[],[],[],[]],[]::[]::t::V::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[],[],s,[],[],[],[],[],[],U,[],[],t],r,rfl,fun _ => rfl⟩⟩
    (o) ([]) (leno)
  exact h0
#print axioms OwnersOk
end SatReview.Gen.Hist.VM.Forward

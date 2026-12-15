import CrossBound
namespace SatReview.Gen.Hist.VM.Cross
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def KeepCode := Start.twin 7 27
def Keep : Flow.Piece := ⟨KeepCode.code,Forge.price KeepCode⟩
def KeepInput (q v j g i z o x m : Bits) (r : Bank) :=
  q::[]::[]::[]::[]::[]::v::j::[]::[]::g::i::z::o::[]::[]::[]::x::m::[]::[]::[]::[]::[]::[]::[]::[]::[]::r
theorem KeepOk (q v j g i z o x m : Bits) (r : Bank) :
    Executes Keep (KeepInput q v j g i z o x m r)
      (q::[]::[]::[]::[]::[]::v::j::[]::[]::g::i::z::o::[]::[]::[]::x::m::[]::[]::[]::[]::[]::[]::[]::[]::j::r) := by
  let bank0 := KeepInput q v j g i z o x m r
  let d := Flow.mass bank0
  have lenj : j.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  apply Flow.charge (p:=KeepCode)
  have h0 := twinOk (i:=6) (j:=26) (F:=fun U V => []::[]::[]::[]::[]::v::U::[]::[]::g::i::z::o::[]::[]::[]::x::m::[]::[]::[]::[]::[]::[]::[]::[]::V::r)
    ⟨fun V => ⟨[[],[],[],[],[],v],[]::[]::g::i::z::o::[]::[]::[]::x::m::[]::[]::[]::[]::[]::[]::[]::[]::V::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[],[],[],[],v,U,[],[],g,i,z,o,[],[],[],x,m,[],[],[],[],[],[],[],[]],r,rfl,fun _ => rfl⟩⟩
    (j) (q) (lenj)
  exact h0
#print axioms KeepOk
end SatReview.Gen.Hist.VM.Cross

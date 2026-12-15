import FlowRaw
namespace SatReview.Gen.Hist.VM.Flow
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial
def retainCode := Start.twin 7 25 ;; Start.twin 17 26
def retain : Piece := ⟨retainCode.code,Forge.price retainCode⟩
def retainInput (q v j g i z o x m : Bits) (r : Bank) :=
  q::[]::[]::[]::[]::[]::v::j::[]::[]::g::i::z::o::[]::[]::[]::x::m::[]::[]::[]::[]::[]::[]::[]::[]::r
theorem retainOk (q v j g i z o x m : Bits) (r : Bank) :
    Executes retain (retainInput q v j g i z o x m r)
      (q::[]::[]::[]::[]::[]::v::j::[]::[]::g::i::z::o::[]::[]::[]::x::m::[]::[]::[]::[]::[]::[]::j::x::r) := by
  let bank0 := retainInput q v j g i z o x m r
  let d := mass bank0
  have lenj : j.length ≤ d := by
    apply field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenx : x.length ≤ d := by
    apply field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  apply charge (p:=retainCode)
  have h0 := twinOk (i:=6) (j:=24) (F:=fun U V => []::[]::[]::[]::[]::v::U::[]::[]::g::i::z::o::[]::[]::[]::x::m::[]::[]::[]::[]::[]::[]::V::[]::r)
    ⟨fun V => ⟨[[],[],[],[],[],v],[]::[]::g::i::z::o::[]::[]::[]::x::m::[]::[]::[]::[]::[]::[]::V::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[],[],[],[],v,U,[],[],g,i,z,o,[],[],[],x,m,[],[],[],[],[],[]],[]::r,rfl,fun _ => rfl⟩⟩
    (j) (q) (lenj)
  have h1 := twinOk (i:=16) (j:=25) (F:=fun U V => []::[]::[]::[]::[]::v::j::[]::[]::g::i::z::o::[]::[]::[]::U::m::[]::[]::[]::[]::[]::[]::j::V::r)
    ⟨fun V => ⟨[[],[],[],[],[],v,j,[],[],g,i,z,o,[],[],[]],m::[]::[]::[]::[]::[]::[]::j::V::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[],[],[],[],v,j,[],[],g,i,z,o,[],[],[],U,m,[],[],[],[],[],[],j],r,rfl,fun _ => rfl⟩⟩
    (x) (q) (lenx)
  exact h0.next (h1)
#print axioms retainOk
end SatReview.Gen.Hist.VM.Flow

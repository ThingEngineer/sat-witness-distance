import SteadyRecur
namespace SatReview.Gen.Hist.VM.Steady
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def CopyCode := Start.twin 42 7
def Copy : Flow.Piece := ⟨CopyCode.code,Forge.price CopyCode⟩
def CopyInput (y v f j k t z w n m a p : Bits) (r : Bank) :=
  []::y::v::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::j::k::t::z::w::n::m::a::p::r
theorem CopyOk (y v f j k t z w n m a p : Bits) (r : Bank) :
    Executes Copy (CopyInput y v f j k t z w n m a p r)
      ([]::y::v::[]::[]::[]::[]::j::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::j::k::t::z::w::n::m::a::p::r) := by
  let bank0 := CopyInput y v f j k t z w n m a p r
  let d := Flow.mass bank0
  have lenj : j.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  apply Flow.charge (p:=CopyCode)
  have h0 := twinOk (i:=41) (j:=6) (F:=fun U V => y::v::[]::[]::[]::[]::V::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::U::k::t::z::w::n::m::a::p::r)
    ⟨fun V => ⟨[y,v,[],[],[],[],V,[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],f],k::t::z::w::n::m::a::p::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[y,v,[],[],[],[]],[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::U::k::t::z::w::n::m::a::p::r,rfl,fun _ => rfl⟩⟩
    (j) ([]) (lenj)
  exact h0
#print axioms CopyOk
end SatReview.Gen.Hist.VM.Steady

import SiftMachine
namespace SatReview.Gen.Hist.VM.Sift
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def SaveCode := Start.twin 21 22
def Save : Flow.Piece := ⟨SaveCode.code,Forge.price SaveCode⟩
def SaveInput (y m w n g o k t : Bits) (r : Bank) :=
  y::[]::[]::[]::[]::m::[]::[]::[]::[]::w::n::[]::[]::[]::[]::[]::[]::g::o::[]::k::[]::t::r
theorem SaveOk (y m w n g o k t : Bits) (r : Bank) :
    Executes Save (SaveInput y m w n g o k t r)
      (y::[]::[]::[]::[]::m::[]::[]::[]::[]::w::n::[]::[]::[]::[]::[]::[]::g::o::[]::k::k::t::r) := by
  let bank0 := SaveInput y m w n g o k t r
  let d := Flow.mass bank0
  have lenk : k.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  apply Flow.charge (p:=SaveCode)
  have h0 := twinOk (i:=20) (j:=21) (F:=fun U V => []::[]::[]::[]::m::[]::[]::[]::[]::w::n::[]::[]::[]::[]::[]::[]::g::o::[]::U::V::t::r)
    ⟨fun V => ⟨[[],[],[],[],m,[],[],[],[],w,n,[],[],[],[],[],[],g,o,[]],V::t::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[],[],[],m,[],[],[],[],w,n,[],[],[],[],[],[],g,o,[],U],t::r,rfl,fun _ => rfl⟩⟩
    (k) (y) (lenk)
  exact h0
#print axioms SaveOk
end SatReview.Gen.Hist.VM.Sift

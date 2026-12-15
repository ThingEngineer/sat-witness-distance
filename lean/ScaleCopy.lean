import ScaleRead
namespace SatReview.Gen.Hist.VM.Scale
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial
def Copy := Start.twin 6 9
theorem CopyOk {d : Nat} (q v j : Bits) (r : Bank)
    (hv : v.length ≤ d) :
    Good d Copy (q::[]::[]::[]::[]::[]::v::j::[]::[]::r)
      (q::[]::[]::[]::[]::[]::v::j::[]::v::r) := by
  have h0 := twinOk (i:=5) (j:=8) (F:=fun U V => []::[]::[]::[]::[]::U::j::[]::V::r)
    ⟨fun V => ⟨[[],[],[],[],[]],j::[]::V::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[],[],[],[],U,j,[]],r,rfl,fun _ => rfl⟩⟩
    (v) (q) (hv)
  exact h0
#print axioms CopyOk
end SatReview.Gen.Hist.VM.Scale

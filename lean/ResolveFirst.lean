import ResolveInit
namespace SatReview.Gen.Hist.VM.Resolve
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def First := Start.twin 6 9
theorem FirstOk {d : Nat} (g i c z w a s : Bits) (r : Bank)
    (ha : a.length ≤ d) :
    Good d First (g::i::c::z::w::[]::a::[]::s::[]::[]::r)
      (g::i::c::z::w::[]::a::[]::s::a::[]::r) := by
  have h0 := twinOk (i:=5) (j:=8) (F:=fun U V => i::c::z::w::[]::U::[]::s::V::[]::r)
    ⟨fun V => ⟨[i,c,z,w,[]],[]::s::V::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[i,c,z,w,[],U,[],s],[]::r,rfl,fun _ => rfl⟩⟩
    (a) (g) (ha)
  exact h0
#print axioms FirstOk
end SatReview.Gen.Hist.VM.Resolve

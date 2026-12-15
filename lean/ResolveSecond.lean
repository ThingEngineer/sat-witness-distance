import ResolveFirst
namespace SatReview.Gen.Hist.VM.Resolve
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def Second := Start.twin 6 10
theorem SecondOk {d : Nat} (g i c z w a s v : Bits) (r : Bank)
    (ha : a.length ≤ d) :
    Good d Second (g::i::c::z::w::[]::a::[]::s::v::[]::r)
      (g::i::c::z::w::[]::a::[]::s::v::a::r) := by
  have h0 := twinOk (i:=5) (j:=9) (F:=fun U V => i::c::z::w::[]::U::[]::s::v::V::r)
    ⟨fun V => ⟨[i,c,z,w,[]],[]::s::v::V::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[i,c,z,w,[],U,[],s,v],r,rfl,fun _ => rfl⟩⟩
    (a) (g) (ha)
  exact h0
#print axioms SecondOk
end SatReview.Gen.Hist.VM.Resolve

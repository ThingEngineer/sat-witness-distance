import QuotasSkip
namespace SatReview.Gen.Hist.VM.Quotas
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def Copy := Start.twin 7 5
theorem CopyOk {d : Nat} (x y t j w a : Bits) (r : Bank)
    (l : a.length ≤ d) :
    Good d Copy (x::y::t::j::w::[]::[]::a::r)
      (x::y::t::j::w::a::[]::a::r) := by
  have h0 := twinOk (i:=6) (j:=4) (F:=fun U V => y::t::j::w::V::[]::U::r)
    ⟨fun V => ⟨[y,t,j,w,V,[]],r,rfl,fun _ => rfl⟩,
     fun U => ⟨[y,t,j,w],[]::U::r,rfl,fun _ => rfl⟩⟩
    (a) (x) (l)
  exact h0
#print axioms CopyOk
end SatReview.Gen.Hist.VM.Quotas

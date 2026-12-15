import MaskGetLeaf
namespace SatReview.Gen.Hist.VM.Mask
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Grove SatReview.Gen.Hist.VM.Canopy
def CopyIndex := Start.twin 11 4
theorem CopyIndexOk {d : Nat} (g i x n u v m s h t j y : Bits) (r : Bank)
    (hj : j.length ≤ d) :
    Good d CopyIndex (g::i::x::n::[]::u::v::m::s::h::t::j::y::r)
      (g::i::x::n::j::u::v::m::s::h::t::j::y::r) := by
  have h0 := twinOk (i:=10) (j:=3) (F:=fun U V => i::x::n::V::u::v::m::s::h::t::U::y::r)
    ⟨fun V => ⟨[i,x,n,V,u,v,m,s,h,t],y::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[i,x,n],u::v::m::s::h::t::U::y::r,rfl,fun _ => rfl⟩⟩
    (j) (g) (hj)
  exact h0
#print axioms CopyIndexOk
end SatReview.Gen.Hist.VM.Mask

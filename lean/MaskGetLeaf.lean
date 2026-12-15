import MaskRead
namespace SatReview.Gen.Hist.VM.Mask
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Grove SatReview.Gen.Hist.VM.Canopy
def GetLeaf := eat 5 ;; fetch 5 2
theorem GetLeafOk {d : Nat} (x : Nat) (g i u v m s h t j y : Bits) (r : Bank)
    (hx : (evenKey x).length ≤ d) :
    Good d GetLeaf (g::i::[]::[]::[]::signal (aux x) u::v::m::s::h::t::j::y::r)
      (g::i::evenKey x::[]::[]::u::v::m::s::h::t::j::y::r) := by
  have h0 := dropBit d [g,i,[],[],[]] (packetWord (evenKey x) u) (v::m::s::h::t::j::y::r) true
  have h1 := fetchAt (i:=5) (j:=2) (F:=fun U V => g::i::V::[]::[]::U::v::m::s::h::t::j::y::r)
    ⟨fun V => ⟨[g,i,V,[],[]],v::m::s::h::t::j::y::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i],[]::[]::U::v::m::s::h::t::j::y::r,rfl,fun _ => rfl⟩⟩ (evenKey x) (u) (hx)
  exact h0.next (h1)
#print axioms GetLeafOk
end SatReview.Gen.Hist.VM.Mask

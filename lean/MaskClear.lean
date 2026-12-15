import MaskChoice
namespace SatReview.Gen.Hist.VM.Mask
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Grove SatReview.Gen.Hist.VM.Canopy
def Clear := wipe 2 ;; wipe 3 ;; put 8 true
theorem ClearOk {d : Nat} (g i x n u v m s : Bits) (r : Bank)
    (hx : x.length ≤ d) (hn : n.length ≤ d) :
    Good d Clear (g::i::x::n::[]::u::v::m::s::r)
      (g::i::[]::[]::[]::u::v::m::(true::s)::r) := by
  have h0 := clearAt [g,i] (x) (n::[]::u::v::m::s::r) (hx)
  have h1 := clearAt [g,i,[]] (n) ([]::u::v::m::s::r) (hn)
  have h2 := write d [g,i,[],[],[],u,v,m] (s) (r) true
  exact h0.next (h1.next (h2))
#print axioms ClearOk
end SatReview.Gen.Hist.VM.Mask

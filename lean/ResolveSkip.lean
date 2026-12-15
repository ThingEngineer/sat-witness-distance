import ReplayListing
namespace SatReview.Gen.Hist.VM.Resolve
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def Skip := fetch 5 7 ;; wipe 7
theorem SkipOk {d : Nat} (g i c z w x xs s : Bits) (r : Bank)
    (hx : x.length ≤ d) :
    Good d Skip (g::i::c::z::w::packetWord x xs::[]::[]::s::r)
      (g::i::c::z::w::xs::[]::[]::s::r) := by
  have h0 := fetchAt (i:=5) (j:=7) (F:=fun U V => g::i::c::z::w::U::[]::V::s::r)
    ⟨fun V => ⟨[g,i,c,z,w],[]::V::s::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i,c,z,w,U,[]],s::r,rfl,fun _ => rfl⟩⟩ (x) (xs) (hx)
  have h1 := clearAt [g,i,c,z,w,xs,[]] (x) (s::r) (hx)
  exact h0.next (h1)
#print axioms SkipOk
end SatReview.Gen.Hist.VM.Resolve

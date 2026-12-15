import StampSpec
namespace SatReview.Gen.Hist.VM.Stamp
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def Load := fetch 4 2
theorem LoadOk {d : Nat} (g a w x s : Bits) (r : Bank)
    (p : x.length ≤ d) :
    Good d Load (g::a::[]::w::(packetWord x s)::r)
      (g::a::x::w::s::r) := by
  have h0 := fetchAt (i:=4) (j:=2) (F:=fun U V => g::a::V::w::U::r)
    ⟨fun V => ⟨[g,a,V,w],r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,a],w::U::r,rfl,fun _ => rfl⟩⟩ (x) (s) (p)
  exact h0
#print axioms LoadOk
end SatReview.Gen.Hist.VM.Stamp

import MatchRowGate
namespace SatReview.Gen.Hist.VM.MatchRow
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def Load := fetch 6 3
theorem LoadOk {d : Nat} (g i a p w x s : Bits) (r : Bank)
    (q : x.length ≤ d) :
    Good d Load (g::i::a::[]::p::w::(packetWord x s)::r)
      (g::i::a::x::p::w::s::r) := by
  have h0 := fetchAt (i:=6) (j:=3) (F:=fun U V => g::i::a::V::p::w::U::r)
    ⟨fun V => ⟨[g,i,a,V,p,w],r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i,a],p::w::U::r,rfl,fun _ => rfl⟩⟩ (x) (s) (q)
  exact h0
#print axioms LoadOk
end SatReview.Gen.Hist.VM.MatchRow

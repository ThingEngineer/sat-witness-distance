import MatchRowUpdate
namespace SatReview.Gen.Hist.VM.MatchRow
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def First := fetch 6 2
theorem FirstOk {d : Nat} (g i w x s : Bits) (r : Bank)
    (p : x.length ≤ d) :
    Good d First (g::i::[]::[]::[]::w::(packetWord x s)::r)
      (g::i::x::[]::[]::w::s::r) := by
  have h0 := fetchAt (i:=6) (j:=2) (F:=fun U V => g::i::V::[]::[]::w::U::r)
    ⟨fun V => ⟨[g,i,V,[],[],w],r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i],[]::[]::w::U::r,rfl,fun _ => rfl⟩⟩ (x) (s) (p)
  exact h0
#print axioms FirstOk
end SatReview.Gen.Hist.VM.MatchRow

import RestoreRankPop
namespace SatReview.Gen.Hist.VM.RestoreRank
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def Drop := fetch 4 6 ;; wipe 6 ;; put 5 true
theorem DropOk {d : Nat} (x y t u : Bits) (r : Bank)
    (l : y.length ≤ d) :
    Good d Drop ([]::x::[]::[]::packetWord y t::u::[]::r)
      ([]::x::[]::[]::t::(true::u)::[]::r) := by
  have h0 := fetchAt (i:=4) (j:=6) (F:=fun U V => []::x::[]::[]::U::u::V::r)
    ⟨fun V => ⟨[[],x,[],[]],u::V::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],x,[],[],U,u],r,rfl,fun _ => rfl⟩⟩ (y) (t) (l)
  have h1 := clearAt [[],x,[],[],t,u] (y) (r) (l)
  have h2 := write d [[],x,[],[],t] (u) ([]::r) true
  exact h0.next (h1.next (h2))
#print axioms DropOk
end SatReview.Gen.Hist.VM.RestoreRank

import QuotasSpec
namespace SatReview.Gen.Hist.VM.Quotas
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def Drop := fetch 4 5 ;; wipe 5
theorem DropOk {d : Nat} (x y t j u w : Bits) (r : Bank)
    (l : u.length ≤ d) :
    Good d Drop (x::y::t::j::(packetWord u w)::[]::r)
      (x::y::t::j::w::[]::r) := by
  have h0 := fetchAt (i:=4) (j:=5) (F:=fun U V => x::y::t::j::U::V::r)
    ⟨fun V => ⟨[x,y,t,j],V::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[x,y,t,j,U],r,rfl,fun _ => rfl⟩⟩ (u) (w) (l)
  have h1 := clearAt [x,y,t,j,w] (u) (r) (l)
  exact h0.next (h1)
#print axioms DropOk
end SatReview.Gen.Hist.VM.Quotas

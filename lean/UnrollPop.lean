import UnrollStore
namespace SatReview.Gen.Hist.VM.Unroll
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def Pop := fetch 1 2 ;; spill 2 6 ;; wipe 2 ;; put 6 true
theorem PopOk {d : Nat} (q acc k u v : Bits) (r : Bank)
    (hv : v.length ≤ d) :
    Good d Pop (q::packetWord v acc::[]::k::[]::[]::u::r)
      (q::acc::[]::k::[]::[]::(true::packetWord (v) (u))::r) := by
  have h0 := fetchAt (i:=1) (j:=2) (F:=fun U V => q::U::V::k::[]::[]::u::r)
    ⟨fun V => ⟨[q],V::k::[]::[]::u::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[q,U],k::[]::[]::u::r,rfl,fun _ => rfl⟩⟩ (v) (acc) (hv)
  have h1 := saveAt (i:=2) (j:=6) (F:=fun U V => q::acc::U::k::[]::[]::V::r)
    ⟨fun V => ⟨[q,acc],k::[]::[]::V::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[q,acc,U,k,[],[]],r,rfl,fun _ => rfl⟩⟩ (v) (u) (hv)
  have h2 := clearAt [q,acc] (v) (k::[]::[]::packetWord (v) (u)::r) (hv)
  have h3 := write d [q,acc,[],k,[],[]] (packetWord (v) (u)) (r) true
  exact h0.next (h1.next (h2.next (h3)))
#print axioms PopOk
end SatReview.Gen.Hist.VM.Unroll

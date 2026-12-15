import SplicePlace
namespace SatReview.Gen.Hist.VM.Splice
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial
def Low := fetch 1 8 ;; spill 8 3 ;; wipe 8
theorem LowOk {d : Nat} (a u t x xs : Bits) (r : Bank)
    (hx : x.length ≤ d) :
    Good d Low (a::packetWord x xs::[]::u::[]::[]::[]::t::[]::r)
      (a::xs::[]::packetWord (x) (u)::[]::[]::[]::t::[]::r) := by
  have h0 := fetchAt (i:=1) (j:=8) (F:=fun U V => a::U::[]::u::[]::[]::[]::t::V::r)
    ⟨fun V => ⟨[a],[]::u::[]::[]::[]::t::V::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[a,U,[],u,[],[],[],t],r,rfl,fun _ => rfl⟩⟩ (x) (xs) (hx)
  have h1 := saveAt (i:=8) (j:=3) (F:=fun U V => a::xs::[]::V::[]::[]::[]::t::U::r)
    ⟨fun V => ⟨[a,xs,[],V,[],[],[],t],r,rfl,fun _ => rfl⟩,
     fun U => ⟨[a,xs,[]],[]::[]::[]::t::U::r,rfl,fun _ => rfl⟩⟩ (x) (u) (hx)
  have h2 := clearAt [a,xs,[],packetWord (x) (u),[],[],[],t] (x) (r) (hx)
  exact h0.next (h1.next (h2))
#print axioms LowOk
end SatReview.Gen.Hist.VM.Splice

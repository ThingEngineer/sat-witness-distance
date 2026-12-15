import LedgerDevice
namespace SatReview.Gen.Hist.VM.Ledger
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def Flip := fetch 7 1 ;; spill 1 8 ;; put 8 true ;; wipe 1
theorem FlipOk {d : Nat} (t x w u : Bits) (r : Bank)
    (l : x.length ≤ d) :
    Good d Flip ([]::[]::[]::[]::[]::[]::t::(packetWord x w)::u::r)
      ([]::[]::[]::[]::[]::[]::t::w::(true::packetWord (x) (u))::r) := by
  have h0 := fetchAt (i:=7) (j:=1) (F:=fun U V => []::V::[]::[]::[]::[]::t::U::u::r)
    ⟨fun V => ⟨[[],V,[],[],[],[],t],u::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[]],[]::[]::[]::[]::t::U::u::r,rfl,fun _ => rfl⟩⟩ (x) (w) (l)
  have h1 := saveAt (i:=1) (j:=8) (F:=fun U V => []::U::[]::[]::[]::[]::t::w::V::r)
    ⟨fun V => ⟨[[]],[]::[]::[]::[]::t::w::V::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],U,[],[],[],[],t,w],r,rfl,fun _ => rfl⟩⟩ (x) (u) (l)
  have h2 := write d [[],x,[],[],[],[],t,w] (packetWord (x) (u)) (r) true
  have h3 := clearAt [[]] (x) ([]::[]::[]::[]::t::w::(true::packetWord (x) (u))::r) (l)
  exact h0.next (h1.next (h2.next (h3)))
#print axioms FlipOk
end SatReview.Gen.Hist.VM.Ledger

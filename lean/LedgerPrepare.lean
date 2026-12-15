import LedgerLoop
namespace SatReview.Gen.Hist.VM.Ledger
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def Prepare := Start.twin 6 3 ;; put 4 false
theorem PrepareOk {d : Nat} (k t : Bits) (v : Bool) (r : Bank)
    (l : t.length ≤ d) :
    Good d Prepare ([]::k::[]::[]::[]::[v]::t::r)
      ([]::k::[]::t::(false::[])::[v]::t::r) := by
  have h0 := twinOk (i:=5) (j:=2) (F:=fun U V => k::[]::V::[]::[v]::U::r)
    ⟨fun V => ⟨[k,[],V,[],[v]],r,rfl,fun _ => rfl⟩,
     fun U => ⟨[k,[]],[]::[v]::U::r,rfl,fun _ => rfl⟩⟩
    (t) ([]) (l)
  have h1 := write d [[],k,[],t] ([]) ([v]::t::r) false
  exact h0.next (h1)
#print axioms PrepareOk
end SatReview.Gen.Hist.VM.Ledger

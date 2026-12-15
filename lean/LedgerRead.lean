import LedgerFlip
namespace SatReview.Gen.Hist.VM.Ledger
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def Read := fetch 8 1 ;; Start.twin 10 5
theorem ReadOk {d : Nat} (t x w u b : Bits) (r : Bank)
    (l : x.length ≤ d) (a : b.length ≤ d) :
    Good d Read ([]::[]::[]::[]::[]::[]::t::[]::(packetWord x w)::u::b::r)
      ([]::x::[]::[]::[]::b::t::[]::w::u::b::r) := by
  have h0 := fetchAt (i:=8) (j:=1) (F:=fun U V => []::V::[]::[]::[]::[]::t::[]::U::u::b::r)
    ⟨fun V => ⟨[[],V,[],[],[],[],t,[]],u::b::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[]],[]::[]::[]::[]::t::[]::U::u::b::r,rfl,fun _ => rfl⟩⟩ (x) (w) (l)
  have h1 := twinOk (i:=9) (j:=4) (F:=fun U V => x::[]::[]::[]::V::t::[]::w::u::U::r)
    ⟨fun V => ⟨[x,[],[],[],V,t,[],w,u],r,rfl,fun _ => rfl⟩,
     fun U => ⟨[x,[],[],[]],t::[]::w::u::U::r,rfl,fun _ => rfl⟩⟩
    (b) ([]) (a)
  exact h0.next (h1)
#print axioms ReadOk
end SatReview.Gen.Hist.VM.Ledger

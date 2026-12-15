import RosterPreserve
namespace SatReview.Gen.Hist.VM.Roster
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Grove SatReview.Gen.Hist.VM.Canopy SatReview.Gen.Hist.VM.Mask
def Clone := Start.twin 14 7
theorem CloneOk {d : Nat} (g i t u v c h : Bits) (r : Bank)
    (hc : c.length ≤ d) :
    Good d Clone (g::i::[]::[]::[]::[]::[]::[]::[]::[]::t::u::[]::v::c::h::[]::r)
      (g::i::[]::[]::[]::[]::[]::c::[]::[]::t::u::[]::v::c::h::[]::r) := by
  have h0 := twinOk (i:=13) (j:=6) (F:=fun U V => i::[]::[]::[]::[]::[]::V::[]::[]::t::u::[]::v::U::h::[]::r)
    ⟨fun V => ⟨[i,[],[],[],[],[],V,[],[],t,u,[],v],h::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[i,[],[],[],[],[]],[]::[]::t::u::[]::v::U::h::[]::r,rfl,fun _ => rfl⟩⟩
    (c) (g) (hc)
  exact h0
#print axioms CloneOk
end SatReview.Gen.Hist.VM.Roster

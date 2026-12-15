import TrialAnd
namespace SatReview.Gen.Hist.VM.Trial
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start
theorem remember {d : Nat} (i c y : Nat) (x : Wire) (g z o t u : Bits) (r : Bank)
    (hi : K (i+1) ≤ d) :
    Good d (spill 1 11) (g::valKey (i+1)::valKey c::digitsOf x::z::o::valKey y::valKey i::[]::[]::t::u::r) (g::valKey (i+1)::valKey c::digitsOf x::z::o::valKey y::valKey i::[]::[]::t::packetWord (valKey (i+1)) u::r) := by
  have h0 := saveAt (i:=1) (j:=11) (F:=fun U V => g::U::valKey c::digitsOf x::z::o::valKey y::valKey i::[]::[]::t::V::r)
    ⟨fun V => ⟨[g],valKey c::digitsOf x::z::o::valKey y::valKey i::[]::[]::t::V::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,U,valKey c,digitsOf x,z,o,valKey y,valKey i,[],[],t],r,rfl,fun _ => rfl⟩⟩ (valKey (i+1)) (u) (keyShort hi)
  exact h0
#print axioms remember
end SatReview.Gen.Hist.VM.Trial

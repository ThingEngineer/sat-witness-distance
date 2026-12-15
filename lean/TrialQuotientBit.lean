import TrialShift
namespace SatReview.Gen.Hist.VM.Trial
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start
def QuotientBit := spill 2 16 ;; wipe 2 ;; wipe 10
theorem QuotientBitOk {d : Nat} (c : Wire) (g i z o t u q : Bits) (r : Bank)
    (hc : (digitsOf c).length ≤ d) (ht : t.length ≤ d) :
    Good d QuotientBit (g::i::digitsOf c::[]::z::o::[]::[]::[]::[]::t::u::[]::[]::[]::[]::q::r)
      (g::i::[]::[]::z::o::[]::[]::[]::[]::[]::u::[]::[]::[]::[]::packetWord (digitsOf c) (q)::r) := by
  have h0 := saveAt (i:=2) (j:=16) (F:=fun U V => g::i::U::[]::z::o::[]::[]::[]::[]::t::u::[]::[]::[]::[]::V::r)
    ⟨fun V => ⟨[g,i],[]::z::o::[]::[]::[]::[]::t::u::[]::[]::[]::[]::V::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i,U,[],z,o,[],[],[],[],t,u,[],[],[],[]],r,rfl,fun _ => rfl⟩⟩ (digitsOf c) (q) (hc)
  have h1 := clearAt [g,i] (digitsOf c) ([]::z::o::[]::[]::[]::[]::t::u::[]::[]::[]::[]::packetWord (digitsOf c) (q)::r) (hc)
  have h2 := clearAt [g,i,[],[],z,o,[],[],[],[]] (t) (u::[]::[]::[]::[]::packetWord (digitsOf c) (q)::r) (ht)
  exact h0.next (h1.next (h2))
#print axioms QuotientBitOk
end SatReview.Gen.Hist.VM.Trial

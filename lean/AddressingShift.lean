import AddressingCut
namespace SatReview.Gen.Hist.VM.Addressing
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def Shift := spill 4 5 ;; wipe 4 ;; fetch 5 6
theorem ShiftOk {d : Nat} (g i v z : Bits) (r : Bank)
    (p : z.length ≤ d) :
    Good d Shift (g::i::v::[]::z::[]::[]::r)
      (g::i::v::[]::[]::[]::z::r) := by
  have h0 := saveAt (i:=4) (j:=5) (F:=fun U V => g::i::v::[]::U::V::[]::r)
    ⟨fun V => ⟨[g,i,v,[]],V::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i,v,[],U],[]::r,rfl,fun _ => rfl⟩⟩ (z) ([]) (p)
  have h1 := clearAt [g,i,v,[]] (z) ((packetWord z [])::[]::r) (p)
  have h2 := fetchAt (i:=5) (j:=6) (F:=fun U V => g::i::v::[]::[]::U::V::r)
    ⟨fun V => ⟨[g,i,v,[],[]],V::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i,v,[],[],U],r,rfl,fun _ => rfl⟩⟩ (z) ([]) (p)
  exact h0.next (h1.next (h2))
#print axioms ShiftOk
end SatReview.Gen.Hist.VM.Addressing

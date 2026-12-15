import CanopyForce
namespace SatReview.Gen.Hist.VM.Canopy
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Grove
theorem access {d : Nat} (i : Nat) (x : Aux) (g : Bits) (r : Bank)
    (hx : short d x) :
    Good d (fetch 5 2) (g::evenKey i::[]::[]::[]::packetWord (keyA x) []::[]::[true,false]::[]::[]::r) (g::evenKey i::keyA x::[]::[]::[]::[]::[true,false]::[]::[]::r) := by
  have h0 := fetchAt (i:=5) (j:=2) (F:=fun U V => g::evenKey i::V::[]::[]::U::[]::[true,false]::[]::[]::r)
    ⟨fun V => ⟨[g,evenKey i,V,[],[]],[]::[true,false]::[]::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,evenKey i],[]::[]::U::[]::[true,false]::[]::[]::r,rfl,fun _ => rfl⟩⟩ (keyA x) ([]) (hx)
  exact h0

def release := wipe 2 ;; eat 7 ;; eat 7
theorem releaseOk {d : Nat} (i : Nat) (x : Aux) (g : Bits) (r : Bank)
    (hx : short d x) :
    Good d release (g::evenKey i::keyA x::[]::[]::[]::[]::[true,false]::[]::[]::r) (g::evenKey i::[]::[]::[]::[]::[]::[]::[]::[]::r) := by
  have h0 := clearAt [g,evenKey i] (keyA x) ([]::[]::[]::[]::[true,false]::[]::[]::r) (hx)
  have h1 := dropBit d [g,evenKey i,[],[],[],[],[]] ([false]) ([]::[]::r) true
  have h2 := dropBit d [g,evenKey i,[],[],[],[],[]] ([]) ([]::[]::r) false
  exact h0.next (h1.next (h2))
#print axioms access
#print axioms releaseOk
end SatReview.Gen.Hist.VM.Canopy

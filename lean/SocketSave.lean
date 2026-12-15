import SocketRight
namespace SatReview.Gen.Hist.VM.Socket
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Grove SatReview.Gen.Hist.VM.Canopy SatReview.Gen.Hist.VM.Mask SatReview.Gen.Hist.VM.Roster
def storeWire := spill 1 8 ;; Start.advance 1 ;; wipe 2 ;; wipe 3 ;; wipe 9
theorem storeWireOk {d i : Nat} (x y : Aux) (a : Wire)
    (hx : short d x) (hy : short d y) (ha : (digitsOf a).length ≤ d) (hi : K (i+1) ≤ d)
    (g u v m o : Bits) (r : Bank) :
    Good d storeWire (g::valKey i::keyA x::keyA y::[]::u::v::m::o::digitsOf a::r) (g::valKey (i+1)::[]::[]::[]::u::v::m::packetWord (valKey i) (o)::[]::r) := by
  have h0 := saveAt (i:=1) (j:=8) (F:=fun U V => g::U::keyA x::keyA y::[]::u::v::m::V::digitsOf a::r)
    ⟨fun V => ⟨[g],keyA x::keyA y::[]::u::v::m::V::digitsOf a::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,U,keyA x,keyA y,[],u,v,m],digitsOf a::r,rfl,fun _ => rfl⟩⟩ (valKey i) (o) (keyShort (Start.earlier hi))
  have h1 := advanceOk (i:=i) (hi) [g] (keyA x::keyA y::[]::u::v::m::packetWord (valKey i) (o)::digitsOf a::r)
  have h2 := clearAt [g,valKey (i+1)] (keyA x) (keyA y::[]::u::v::m::packetWord (valKey i) (o)::digitsOf a::r) (hx)
  have h3 := clearAt [g,valKey (i+1),[]] (keyA y) ([]::u::v::m::packetWord (valKey i) (o)::digitsOf a::r) (hy)
  have h4 := clearAt [g,valKey (i+1),[],[],[],u,v,m,packetWord (valKey i) (o)] (digitsOf a) (r) (ha)
  exact h0.next (h1.next (h2.next (h3.next (h4))))
#print axioms storeWireOk
end SatReview.Gen.Hist.VM.Socket

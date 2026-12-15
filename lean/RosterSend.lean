import RosterCount
namespace SatReview.Gen.Hist.VM.Roster
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Grove SatReview.Gen.Hist.VM.Canopy SatReview.Gen.Hist.VM.Mask
def Send := eat 3 ;; fetch 3 2 ;; spill 2 16 ;; put 16 true ;; wipe 2
theorem SendOk {d : Nat} (g i m t u v c h : Bits) (j : Nat) (ys : List Nat) (r : Bank)
    (hj : j ≤ d) :
    Good d Send (g::i::[]::Mask.table (down (j+1))::[]::[]::[]::[]::m::[]::t::u::[]::v::c::h::Mask.table ys::r)
      (g::i::[]::Mask.table (down j)::[]::[]::[]::[]::m::[]::t::u::[]::v::c::h::(true::packetWord (Forge.binary j) (Mask.table ys))::r) := by
  have h0 := dropBit d [g,i,[]] (packetWord (Forge.binary j) (Mask.table (down j))) ([]::[]::[]::[]::m::[]::t::u::[]::v::c::h::Mask.table ys::r) true
  have h1 := fetchAt (i:=3) (j:=2) (F:=fun U V => g::i::V::U::[]::[]::[]::[]::m::[]::t::u::[]::v::c::h::Mask.table ys::r)
    ⟨fun V => ⟨[g,i,V],[]::[]::[]::[]::m::[]::t::u::[]::v::c::h::Mask.table ys::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i],U::[]::[]::[]::[]::m::[]::t::u::[]::v::c::h::Mask.table ys::r,rfl,fun _ => rfl⟩⟩ (Forge.binary j) (Mask.table (down j)) (Nat.le_trans (binSize j) hj)
  have h2 := saveAt (i:=2) (j:=16) (F:=fun U V => g::i::U::Mask.table (down j)::[]::[]::[]::[]::m::[]::t::u::[]::v::c::h::V::r)
    ⟨fun V => ⟨[g,i],Mask.table (down j)::[]::[]::[]::[]::m::[]::t::u::[]::v::c::h::V::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i,U,Mask.table (down j),[],[],[],[],m,[],t,u,[],v,c,h],r,rfl,fun _ => rfl⟩⟩ (Forge.binary j) (Mask.table ys) (Nat.le_trans (binSize j) hj)
  have h3 := write d [g,i,Forge.binary j,Mask.table (down j),[],[],[],[],m,[],t,u,[],v,c,h] (packetWord (Forge.binary j) (Mask.table ys)) (r) true
  have h4 := clearAt [g,i] (Forge.binary j) (Mask.table (down j)::[]::[]::[]::[]::m::[]::t::u::[]::v::c::h::(true::packetWord (Forge.binary j) (Mask.table ys))::r) (Nat.le_trans (binSize j) hj)
  exact h0.next (h1.next (h2.next (h3.next (h4))))
#print axioms SendOk
end SatReview.Gen.Hist.VM.Roster

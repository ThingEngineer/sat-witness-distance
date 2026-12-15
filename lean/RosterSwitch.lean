import RosterFirst
namespace SatReview.Gen.Hist.VM.Roster
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Grove SatReview.Gen.Hist.VM.Canopy SatReview.Gen.Hist.VM.Mask
def Switch := wipe 16 ;; wipe 11 ;; put 11 false ;; Start.twin 15 17 ;; Start.twin 18 16
theorem SwitchOk {d : Nat} (g i t m v c y z : Bits) (r : Bank)
    (hm : m.length ≤ d) (hy : y.length ≤ d) (hz : z.length ≤ d) :
    Good d Switch (g::i::[]::[]::[]::[]::[]::[]::[]::[]::t::m::[]::v::c::m::y::[]::z::r)
      (g::i::[]::[]::[]::[]::[]::[]::[]::[]::t::(false::[])::[]::v::c::m::z::m::z::r) := by
  have h0 := clearAt [g,i,[],[],[],[],[],[],[],[],t,m,[],v,c,m] (y) ([]::z::r) (hy)
  have h1 := clearAt [g,i,[],[],[],[],[],[],[],[],t] (m) ([]::v::c::m::[]::[]::z::r) (hm)
  have h2 := write d [g,i,[],[],[],[],[],[],[],[],t] ([]) ([]::v::c::m::[]::[]::z::r) false
  have h3 := twinOk (i:=14) (j:=16) (F:=fun U V => i::[]::[]::[]::[]::[]::[]::[]::[]::t::(false::[])::[]::v::c::U::[]::V::z::r)
    ⟨fun V => ⟨[i,[],[],[],[],[],[],[],[],t,(false::[]),[],v,c],[]::V::z::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[i,[],[],[],[],[],[],[],[],t,(false::[]),[],v,c,U,[]],z::r,rfl,fun _ => rfl⟩⟩
    (m) (g) (hm)
  have h4 := twinOk (i:=17) (j:=15) (F:=fun U V => i::[]::[]::[]::[]::[]::[]::[]::[]::t::(false::[])::[]::v::c::m::V::m::U::r)
    ⟨fun V => ⟨[i,[],[],[],[],[],[],[],[],t,(false::[]),[],v,c,m,V,m],r,rfl,fun _ => rfl⟩,
     fun U => ⟨[i,[],[],[],[],[],[],[],[],t,(false::[]),[],v,c,m],m::U::r,rfl,fun _ => rfl⟩⟩
    (z) (g) (hz)
  exact h0.next (h1.next (h2.next (h3.next (h4))))
#print axioms SwitchOk
end SatReview.Gen.Hist.VM.Roster

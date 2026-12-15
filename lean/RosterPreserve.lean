import RosterRange
namespace SatReview.Gen.Hist.VM.Roster
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Grove SatReview.Gen.Hist.VM.Canopy SatReview.Gen.Hist.VM.Mask
def Preserve := Start.twin 7 14 ;; Start.twin 9 15 ;; Start.twin 9 17 ;; put 11 false
theorem PreserveOk {d : Nat} (g i t m h : Bits) (r : Bank)
    (hm : m.length ≤ d) (hh : h.length ≤ d) :
    Good d Preserve (g::i::[]::[]::[]::t::[]::m::[]::h::[]::[]::[]::[]::[]::[]::[]::[]::r)
      (g::i::[]::[]::[]::t::[]::m::[]::h::[]::(false::[])::[]::[]::m::h::[]::h::r) := by
  have h0 := twinOk (i:=6) (j:=13) (F:=fun U V => i::[]::[]::[]::t::[]::U::[]::h::[]::[]::[]::[]::V::[]::[]::[]::r)
    ⟨fun V => ⟨[i,[],[],[],t,[]],[]::h::[]::[]::[]::[]::V::[]::[]::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[i,[],[],[],t,[],U,[],h,[],[],[],[]],[]::[]::[]::r,rfl,fun _ => rfl⟩⟩
    (m) (g) (hm)
  have h1 := twinOk (i:=8) (j:=14) (F:=fun U V => i::[]::[]::[]::t::[]::m::[]::U::[]::[]::[]::[]::m::V::[]::[]::r)
    ⟨fun V => ⟨[i,[],[],[],t,[],m,[]],[]::[]::[]::[]::m::V::[]::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[i,[],[],[],t,[],m,[],U,[],[],[],[],m],[]::[]::r,rfl,fun _ => rfl⟩⟩
    (h) (g) (hh)
  have h2 := twinOk (i:=8) (j:=16) (F:=fun U V => i::[]::[]::[]::t::[]::m::[]::U::[]::[]::[]::[]::m::h::[]::V::r)
    ⟨fun V => ⟨[i,[],[],[],t,[],m,[]],[]::[]::[]::[]::m::h::[]::V::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[i,[],[],[],t,[],m,[],U,[],[],[],[],m,h,[]],r,rfl,fun _ => rfl⟩⟩
    (h) (g) (hh)
  have h3 := write d [g,i,[],[],[],t,[],m,[],h,[]] ([]) ([]::[]::m::h::[]::h::r) false
  exact h0.next (h1.next (h2.next (h3)))
#print axioms PreserveOk
end SatReview.Gen.Hist.VM.Roster

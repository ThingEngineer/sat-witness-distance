import BypassRoom
namespace SatReview.Gen.Hist.VM.Bypass
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Grove SatReview.Gen.Hist.VM.Canopy SatReview.Gen.Hist.VM.Mask SatReview.Gen.Hist.VM.Roster
def Prepare := Start.twin 5 2 ;; Start.twin 19 14 ;; Start.twin 19 15
theorem PrepareOk {d : Nat} (g i z o n x u v m : Bits) (r : Bank)
    (ho : o.length ≤ d) (hm : m.length ≤ d) :
    Good d Prepare (g::i::[]::[]::z::o::[]::[]::[]::[]::n::[]::x::[]::[]::[]::[]::u::v::m::r)
      (g::i::o::[]::z::o::[]::[]::[]::[]::n::[]::x::[]::m::m::[]::u::v::m::r) := by
  have h0 := twinOk (i:=4) (j:=1) (F:=fun U V => i::V::[]::z::U::[]::[]::[]::[]::n::[]::x::[]::[]::[]::[]::u::v::m::r)
    ⟨fun V => ⟨[i,V,[],z],[]::[]::[]::[]::n::[]::x::[]::[]::[]::[]::u::v::m::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[i],[]::z::U::[]::[]::[]::[]::n::[]::x::[]::[]::[]::[]::u::v::m::r,rfl,fun _ => rfl⟩⟩
    (o) (g) (ho)
  have h1 := twinOk (i:=18) (j:=13) (F:=fun U V => i::o::[]::z::o::[]::[]::[]::[]::n::[]::x::[]::V::[]::[]::u::v::U::r)
    ⟨fun V => ⟨[i,o,[],z,o,[],[],[],[],n,[],x,[],V,[],[],u,v],r,rfl,fun _ => rfl⟩,
     fun U => ⟨[i,o,[],z,o,[],[],[],[],n,[],x,[]],[]::[]::u::v::U::r,rfl,fun _ => rfl⟩⟩
    (m) (g) (hm)
  have h2 := twinOk (i:=18) (j:=14) (F:=fun U V => i::o::[]::z::o::[]::[]::[]::[]::n::[]::x::[]::m::V::[]::u::v::U::r)
    ⟨fun V => ⟨[i,o,[],z,o,[],[],[],[],n,[],x,[],m,V,[],u,v],r,rfl,fun _ => rfl⟩,
     fun U => ⟨[i,o,[],z,o,[],[],[],[],n,[],x,[],m],[]::u::v::U::r,rfl,fun _ => rfl⟩⟩
    (m) (g) (hm)
  exact h0.next (h1.next (h2))
#print axioms PrepareOk
end SatReview.Gen.Hist.VM.Bypass

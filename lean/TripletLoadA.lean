import TripletLoadB
namespace SatReview.Gen.Hist.VM.Triplet
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def LoadA := fetch 11 2 ;; shiftWord 2 8 ;; Start.twin 12 10
theorem LoadAOk {d : Nat} (f x w s m : Bits) (r : Bank) (p : w.length ≤ d) (q : m.length ≤ d) :
    Good d LoadA ([]::f::[]::[]::[]::[]::[]::x::[]::[]::[]::(frame w s)::m::r)
      ([]::f::[]::[]::[]::[]::[]::x::w::[]::m::s::m::r) := by
  rw [revPacket]
  have h0 := fetchAt (i:=11) (j:=2) (F:=fun U V => []::f::V::[]::[]::[]::[]::x::[]::[]::[]::U::m::r)
    ⟨fun V => ⟨[[],f,V,[],[],[],[],x,[],[],[]],m::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],f],[]::[]::[]::[]::x::[]::[]::[]::U::m::r,rfl,fun _ => rfl⟩⟩ (rev w []) (s) (revShort p)
  have h1 := Forge.shiftAt (i:=2) (j:=8) (F:=fun U V => []::f::U::[]::[]::[]::[]::x::V::[]::[]::s::m::r)
    ⟨fun V => ⟨[[],f],[]::[]::[]::[]::x::V::[]::[]::s::m::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],f,U,[],[],[],[],x],[]::[]::s::m::r,rfl,fun _ => rfl⟩⟩ (rev w []) [] (revShort p)
  rw [undo] at h1
  have h2 := twinOk (i:=11) (j:=9) (F:=fun U V => f::[]::[]::[]::[]::[]::x::w::[]::V::s::U::r)
    ⟨fun V => ⟨[f,[],[],[],[],[],x,w,[],V,s],r,rfl,fun _ => rfl⟩,
     fun U => ⟨[f,[],[],[],[],[],x,w,[]],s::U::r,rfl,fun _ => rfl⟩⟩
    (m) ([]) (q)
  exact h0.next (h1.next (h2))
#print axioms LoadAOk
end SatReview.Gen.Hist.VM.Triplet

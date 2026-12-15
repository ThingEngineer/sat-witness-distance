import TripletWord
namespace SatReview.Gen.Hist.VM.Triplet
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def LoadB := fetch 10 2 ;; shiftWord 2 9 ;; Start.twin 12 6
theorem LoadBOk {d : Nat} (f x a u w s m : Bits) (r : Bank) (p : w.length ≤ d) (q : m.length ≤ d) :
    Good d LoadB ([]::f::[]::[]::[]::[]::[]::x::a::[]::(frame w s)::u::m::r)
      ([]::f::[]::[]::[]::[]::m::x::a::w::s::u::m::r) := by
  rw [revPacket]
  have h0 := fetchAt (i:=10) (j:=2) (F:=fun U V => []::f::V::[]::[]::[]::[]::x::a::[]::U::u::m::r)
    ⟨fun V => ⟨[[],f,V,[],[],[],[],x,a,[]],u::m::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],f],[]::[]::[]::[]::x::a::[]::U::u::m::r,rfl,fun _ => rfl⟩⟩ (rev w []) (s) (revShort p)
  have h1 := Forge.shiftAt (i:=2) (j:=9) (F:=fun U V => []::f::U::[]::[]::[]::[]::x::a::V::s::u::m::r)
    ⟨fun V => ⟨[[],f],[]::[]::[]::[]::x::a::V::s::u::m::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],f,U,[],[],[],[],x,a],s::u::m::r,rfl,fun _ => rfl⟩⟩ (rev w []) [] (revShort p)
  rw [undo] at h1
  have h2 := twinOk (i:=11) (j:=5) (F:=fun U V => f::[]::[]::[]::[]::V::x::a::w::s::u::U::r)
    ⟨fun V => ⟨[f,[],[],[],[],V,x,a,w,s,u],r,rfl,fun _ => rfl⟩,
     fun U => ⟨[f,[],[],[],[]],x::a::w::s::u::U::r,rfl,fun _ => rfl⟩⟩
    (m) ([]) (q)
  exact h0.next (h1.next (h2))
#print axioms LoadBOk
end SatReview.Gen.Hist.VM.Triplet

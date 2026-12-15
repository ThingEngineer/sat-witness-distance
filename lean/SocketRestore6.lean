import SocketRestore5
namespace SatReview.Gen.Hist.VM.Socket
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Grove SatReview.Gen.Hist.VM.Canopy SatReview.Gen.Hist.VM.Mask SatReview.Gen.Hist.VM.Roster
def move6 (p : Bool) := fetch 13 2 ;; spill 2 6 ;; put 6 p ;; wipe 2 ;; put 7 true
theorem move6Ok {d : Nat} (x : Aux) (g i a b m t s u c h v y w : Bits) (r : Bank)
    (hx : short d x) :
    Good d (move6 x.pos) (g::i::[]::[]::[]::a::b::m::[]::[]::t::s::[]::packetWord (keyA x) u::c::h::v::[]::y::w::r)
      (g::i::[]::[]::[]::a::(x.pos::packetWord (keyA x) (b))::(true::m)::[]::[]::t::s::[]::u::c::h::v::[]::y::w::r) := by
  have h0 := fetchAt (i:=13) (j:=2) (F:=fun U V => g::i::V::[]::[]::a::b::m::[]::[]::t::s::[]::U::c::h::v::[]::y::w::r)
    ⟨fun V => ⟨[g,i,V,[],[],a,b,m,[],[],t,s,[]],c::h::v::[]::y::w::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i],[]::[]::a::b::m::[]::[]::t::s::[]::U::c::h::v::[]::y::w::r,rfl,fun _ => rfl⟩⟩ (keyA x) (u) (hx)
  have h1 := saveAt (i:=2) (j:=6) (F:=fun U V => g::i::U::[]::[]::a::V::m::[]::[]::t::s::[]::u::c::h::v::[]::y::w::r)
    ⟨fun V => ⟨[g,i],[]::[]::a::V::m::[]::[]::t::s::[]::u::c::h::v::[]::y::w::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i,U,[],[],a],m::[]::[]::t::s::[]::u::c::h::v::[]::y::w::r,rfl,fun _ => rfl⟩⟩ (keyA x) (b) (hx)
  have h2 := write d [g,i,keyA x,[],[],a] (packetWord (keyA x) (b)) (m::[]::[]::t::s::[]::u::c::h::v::[]::y::w::r) x.pos
  have h3 := clearAt [g,i] (keyA x) ([]::[]::a::(x.pos::packetWord (keyA x) (b))::m::[]::[]::t::s::[]::u::c::h::v::[]::y::w::r) (hx)
  have h4 := write d [g,i,[],[],[],a,(x.pos::packetWord (keyA x) (b))] (m) ([]::[]::t::s::[]::u::c::h::v::[]::y::w::r) true
  exact h0.next (h1.next (h2.next (h3.next (h4))))
#print axioms move6Ok
end SatReview.Gen.Hist.VM.Socket

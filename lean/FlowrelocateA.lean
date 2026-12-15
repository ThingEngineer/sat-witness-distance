import Flowretain
namespace SatReview.Gen.Hist.VM.Flow
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial
def relocateACode := wipe 5 ;; spill 0 2 ;; wipe 0 ;; fetch 2 22 ;; spill 1 2 ;; wipe 1 ;; fetch 2 23 ;; spill 8 2 ;; wipe 8 ;; fetch 2 19 ;; spill 9 2 ;; wipe 9 ;; fetch 2 24
def relocateA : Piece := ⟨relocateACode.code,Forge.price relocateACode⟩
def relocateAInput (t u k b v g i z o x m j : Bits) (r : Bank) :=
  t::u::[]::[]::[]::k::[]::[]::b::v::g::i::z::o::[]::[]::[]::x::m::[]::[]::[]::[]::[]::[]::j::x::r
theorem relocateAOk (t u k b v g i z o x m j : Bits) (r : Bank) :
    Executes relocateA (relocateAInput t u k b v g i z o x m j r)
      ([]::[]::[]::[]::[]::[]::[]::[]::[]::[]::g::i::z::o::[]::[]::[]::x::m::b::[]::[]::t::u::v::j::x::r) := by
  let bank0 := relocateAInput t u k b v g i z o x m j r
  let d := mass bank0
  have lenk : k.length ≤ d := by
    apply field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lent : t.length ≤ d := by
    apply field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenu : u.length ≤ d := by
    apply field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenb : b.length ≤ d := by
    apply field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenv : v.length ≤ d := by
    apply field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  apply charge (p:=relocateACode)
  have h0 := clearAt [t,u,[],[],[]] (k) ([]::[]::b::v::g::i::z::o::[]::[]::[]::x::m::[]::[]::[]::[]::[]::[]::j::x::r) (lenk)
  have h1 := saveAt (i:=0) (j:=2) (F:=fun U V => U::u::V::[]::[]::[]::[]::[]::b::v::g::i::z::o::[]::[]::[]::x::m::[]::[]::[]::[]::[]::[]::j::x::r)
    ⟨fun V => ⟨[],u::V::[]::[]::[]::[]::[]::b::v::g::i::z::o::[]::[]::[]::x::m::[]::[]::[]::[]::[]::[]::j::x::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[U,u],[]::[]::[]::[]::[]::b::v::g::i::z::o::[]::[]::[]::x::m::[]::[]::[]::[]::[]::[]::j::x::r,rfl,fun _ => rfl⟩⟩ (t) ([]) (lent)
  have h2 := clearAt [] (t) (u::packetWord (t) ([])::[]::[]::[]::[]::[]::b::v::g::i::z::o::[]::[]::[]::x::m::[]::[]::[]::[]::[]::[]::j::x::r) (lent)
  have h3 := fetchAt (i:=2) (j:=22) (F:=fun U V => []::u::U::[]::[]::[]::[]::[]::b::v::g::i::z::o::[]::[]::[]::x::m::[]::[]::[]::V::[]::[]::j::x::r)
    ⟨fun V => ⟨[[],u],[]::[]::[]::[]::[]::b::v::g::i::z::o::[]::[]::[]::x::m::[]::[]::[]::V::[]::[]::j::x::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],u,U,[],[],[],[],[],b,v,g,i,z,o,[],[],[],x,m,[],[],[]],[]::[]::j::x::r,rfl,fun _ => rfl⟩⟩ (t) ([]) (lent)
  have h4 := saveAt (i:=1) (j:=2) (F:=fun U V => []::U::V::[]::[]::[]::[]::[]::b::v::g::i::z::o::[]::[]::[]::x::m::[]::[]::[]::t::[]::[]::j::x::r)
    ⟨fun V => ⟨[[]],V::[]::[]::[]::[]::[]::b::v::g::i::z::o::[]::[]::[]::x::m::[]::[]::[]::t::[]::[]::j::x::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],U],[]::[]::[]::[]::[]::b::v::g::i::z::o::[]::[]::[]::x::m::[]::[]::[]::t::[]::[]::j::x::r,rfl,fun _ => rfl⟩⟩ (u) ([]) (lenu)
  have h5 := clearAt [[]] (u) (packetWord (u) ([])::[]::[]::[]::[]::[]::b::v::g::i::z::o::[]::[]::[]::x::m::[]::[]::[]::t::[]::[]::j::x::r) (lenu)
  have h6 := fetchAt (i:=2) (j:=23) (F:=fun U V => []::[]::U::[]::[]::[]::[]::[]::b::v::g::i::z::o::[]::[]::[]::x::m::[]::[]::[]::t::V::[]::j::x::r)
    ⟨fun V => ⟨[[],[]],[]::[]::[]::[]::[]::b::v::g::i::z::o::[]::[]::[]::x::m::[]::[]::[]::t::V::[]::j::x::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[],U,[],[],[],[],[],b,v,g,i,z,o,[],[],[],x,m,[],[],[],t],[]::j::x::r,rfl,fun _ => rfl⟩⟩ (u) ([]) (lenu)
  have h7 := saveAt (i:=8) (j:=2) (F:=fun U V => []::[]::V::[]::[]::[]::[]::[]::U::v::g::i::z::o::[]::[]::[]::x::m::[]::[]::[]::t::u::[]::j::x::r)
    ⟨fun V => ⟨[[],[],V,[],[],[],[],[]],v::g::i::z::o::[]::[]::[]::x::m::[]::[]::[]::t::u::[]::j::x::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[]],[]::[]::[]::[]::[]::U::v::g::i::z::o::[]::[]::[]::x::m::[]::[]::[]::t::u::[]::j::x::r,rfl,fun _ => rfl⟩⟩ (b) ([]) (lenb)
  have h8 := clearAt [[],[],packetWord (b) ([]),[],[],[],[],[]] (b) (v::g::i::z::o::[]::[]::[]::x::m::[]::[]::[]::t::u::[]::j::x::r) (lenb)
  have h9 := fetchAt (i:=2) (j:=19) (F:=fun U V => []::[]::U::[]::[]::[]::[]::[]::[]::v::g::i::z::o::[]::[]::[]::x::m::V::[]::[]::t::u::[]::j::x::r)
    ⟨fun V => ⟨[[],[]],[]::[]::[]::[]::[]::[]::v::g::i::z::o::[]::[]::[]::x::m::V::[]::[]::t::u::[]::j::x::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[],U,[],[],[],[],[],[],v,g,i,z,o,[],[],[],x,m],[]::[]::t::u::[]::j::x::r,rfl,fun _ => rfl⟩⟩ (b) ([]) (lenb)
  have h10 := saveAt (i:=9) (j:=2) (F:=fun U V => []::[]::V::[]::[]::[]::[]::[]::[]::U::g::i::z::o::[]::[]::[]::x::m::b::[]::[]::t::u::[]::j::x::r)
    ⟨fun V => ⟨[[],[],V,[],[],[],[],[],[]],g::i::z::o::[]::[]::[]::x::m::b::[]::[]::t::u::[]::j::x::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[]],[]::[]::[]::[]::[]::[]::U::g::i::z::o::[]::[]::[]::x::m::b::[]::[]::t::u::[]::j::x::r,rfl,fun _ => rfl⟩⟩ (v) ([]) (lenv)
  have h11 := clearAt [[],[],packetWord (v) ([]),[],[],[],[],[],[]] (v) (g::i::z::o::[]::[]::[]::x::m::b::[]::[]::t::u::[]::j::x::r) (lenv)
  have h12 := fetchAt (i:=2) (j:=24) (F:=fun U V => []::[]::U::[]::[]::[]::[]::[]::[]::[]::g::i::z::o::[]::[]::[]::x::m::b::[]::[]::t::u::V::j::x::r)
    ⟨fun V => ⟨[[],[]],[]::[]::[]::[]::[]::[]::[]::g::i::z::o::[]::[]::[]::x::m::b::[]::[]::t::u::V::j::x::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[],U,[],[],[],[],[],[],[],g,i,z,o,[],[],[],x,m,b,[],[],t,u],j::x::r,rfl,fun _ => rfl⟩⟩ (v) ([]) (lenv)
  exact h0.next (h1.next (h2.next (h3.next (h4.next (h5.next (h6.next (h7.next (h8.next (h9.next (h10.next (h11.next (h12))))))))))))
#print axioms relocateAOk
end SatReview.Gen.Hist.VM.Flow

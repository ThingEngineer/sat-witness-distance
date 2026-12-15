import FlowFlip
namespace SatReview.Gen.Hist.VM.Flow
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial
def layoutACode := eat 1 ;; put 1 false ;; spill 4 2 ;; wipe 4 ;; fetch 2 20 ;; spill 5 2 ;; wipe 5 ;; fetch 2 21 ;; spill 16 2 ;; wipe 16 ;; fetch 2 4 ;; spill 18 2 ;; wipe 18 ;; fetch 2 5 ;; spill 24 2 ;; wipe 24 ;; fetch 2 18
def layoutA : Piece := ⟨layoutACode.code,Forge.price layoutACode⟩
def layoutAInput (g i z o s q m t u v j x : Bits) (r : Bank) :=
  g::(true::i)::[]::[]::z::o::[]::[]::[]::[]::[]::[]::s::[]::[]::[]::q::[]::m::[]::[]::[]::t::u::v::j::x::r
theorem layoutAOk (g i z o s q m t u v j x : Bits) (r : Bank) :
    Executes layoutA (layoutAInput g i z o s q m t u v j x r)
      (g::(false::i)::[]::[]::q::m::[]::[]::[]::[]::[]::[]::s::[]::[]::[]::[]::[]::v::[]::z::o::t::u::[]::j::x::r) := by
  let bank0 := layoutAInput g i z o s q m t u v j x r
  let d := mass bank0
  have lenz : z.length ≤ d := by
    apply field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have leno : o.length ≤ d := by
    apply field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenq : q.length ≤ d := by
    apply field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenm : m.length ≤ d := by
    apply field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenv : v.length ≤ d := by
    apply field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  apply charge (p:=layoutACode)
  have h0 := dropBit d [g] (i) ([]::[]::z::o::[]::[]::[]::[]::[]::[]::s::[]::[]::[]::q::[]::m::[]::[]::[]::t::u::v::j::x::r) true
  have h1 := write d [g] (i) ([]::[]::z::o::[]::[]::[]::[]::[]::[]::s::[]::[]::[]::q::[]::m::[]::[]::[]::t::u::v::j::x::r) false
  have h2 := saveAt (i:=4) (j:=2) (F:=fun U V => g::(false::i)::V::[]::U::o::[]::[]::[]::[]::[]::[]::s::[]::[]::[]::q::[]::m::[]::[]::[]::t::u::v::j::x::r)
    ⟨fun V => ⟨[g,(false::i),V,[]],o::[]::[]::[]::[]::[]::[]::s::[]::[]::[]::q::[]::m::[]::[]::[]::t::u::v::j::x::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,(false::i)],[]::U::o::[]::[]::[]::[]::[]::[]::s::[]::[]::[]::q::[]::m::[]::[]::[]::t::u::v::j::x::r,rfl,fun _ => rfl⟩⟩ (z) ([]) (lenz)
  have h3 := clearAt [g,(false::i),packetWord (z) ([]),[]] (z) (o::[]::[]::[]::[]::[]::[]::s::[]::[]::[]::q::[]::m::[]::[]::[]::t::u::v::j::x::r) (lenz)
  have h4 := fetchAt (i:=2) (j:=20) (F:=fun U V => g::(false::i)::U::[]::[]::o::[]::[]::[]::[]::[]::[]::s::[]::[]::[]::q::[]::m::[]::V::[]::t::u::v::j::x::r)
    ⟨fun V => ⟨[g,(false::i)],[]::[]::o::[]::[]::[]::[]::[]::[]::s::[]::[]::[]::q::[]::m::[]::V::[]::t::u::v::j::x::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,(false::i),U,[],[],o,[],[],[],[],[],[],s,[],[],[],q,[],m,[]],[]::t::u::v::j::x::r,rfl,fun _ => rfl⟩⟩ (z) ([]) (lenz)
  have h5 := saveAt (i:=5) (j:=2) (F:=fun U V => g::(false::i)::V::[]::[]::U::[]::[]::[]::[]::[]::[]::s::[]::[]::[]::q::[]::m::[]::z::[]::t::u::v::j::x::r)
    ⟨fun V => ⟨[g,(false::i),V,[],[]],[]::[]::[]::[]::[]::[]::s::[]::[]::[]::q::[]::m::[]::z::[]::t::u::v::j::x::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,(false::i)],[]::[]::U::[]::[]::[]::[]::[]::[]::s::[]::[]::[]::q::[]::m::[]::z::[]::t::u::v::j::x::r,rfl,fun _ => rfl⟩⟩ (o) ([]) (leno)
  have h6 := clearAt [g,(false::i),packetWord (o) ([]),[],[]] (o) ([]::[]::[]::[]::[]::[]::s::[]::[]::[]::q::[]::m::[]::z::[]::t::u::v::j::x::r) (leno)
  have h7 := fetchAt (i:=2) (j:=21) (F:=fun U V => g::(false::i)::U::[]::[]::[]::[]::[]::[]::[]::[]::[]::s::[]::[]::[]::q::[]::m::[]::z::V::t::u::v::j::x::r)
    ⟨fun V => ⟨[g,(false::i)],[]::[]::[]::[]::[]::[]::[]::[]::[]::s::[]::[]::[]::q::[]::m::[]::z::V::t::u::v::j::x::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,(false::i),U,[],[],[],[],[],[],[],[],[],s,[],[],[],q,[],m,[],z],t::u::v::j::x::r,rfl,fun _ => rfl⟩⟩ (o) ([]) (leno)
  have h8 := saveAt (i:=16) (j:=2) (F:=fun U V => g::(false::i)::V::[]::[]::[]::[]::[]::[]::[]::[]::[]::s::[]::[]::[]::U::[]::m::[]::z::o::t::u::v::j::x::r)
    ⟨fun V => ⟨[g,(false::i),V,[],[],[],[],[],[],[],[],[],s,[],[],[]],[]::m::[]::z::o::t::u::v::j::x::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,(false::i)],[]::[]::[]::[]::[]::[]::[]::[]::[]::s::[]::[]::[]::U::[]::m::[]::z::o::t::u::v::j::x::r,rfl,fun _ => rfl⟩⟩ (q) ([]) (lenq)
  have h9 := clearAt [g,(false::i),packetWord (q) ([]),[],[],[],[],[],[],[],[],[],s,[],[],[]] (q) ([]::m::[]::z::o::t::u::v::j::x::r) (lenq)
  have h10 := fetchAt (i:=2) (j:=4) (F:=fun U V => g::(false::i)::U::[]::V::[]::[]::[]::[]::[]::[]::[]::s::[]::[]::[]::[]::[]::m::[]::z::o::t::u::v::j::x::r)
    ⟨fun V => ⟨[g,(false::i)],[]::V::[]::[]::[]::[]::[]::[]::[]::s::[]::[]::[]::[]::[]::m::[]::z::o::t::u::v::j::x::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,(false::i),U,[]],[]::[]::[]::[]::[]::[]::[]::s::[]::[]::[]::[]::[]::m::[]::z::o::t::u::v::j::x::r,rfl,fun _ => rfl⟩⟩ (q) ([]) (lenq)
  have h11 := saveAt (i:=18) (j:=2) (F:=fun U V => g::(false::i)::V::[]::q::[]::[]::[]::[]::[]::[]::[]::s::[]::[]::[]::[]::[]::U::[]::z::o::t::u::v::j::x::r)
    ⟨fun V => ⟨[g,(false::i),V,[],q,[],[],[],[],[],[],[],s,[],[],[],[],[]],[]::z::o::t::u::v::j::x::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,(false::i)],[]::q::[]::[]::[]::[]::[]::[]::[]::s::[]::[]::[]::[]::[]::U::[]::z::o::t::u::v::j::x::r,rfl,fun _ => rfl⟩⟩ (m) ([]) (lenm)
  have h12 := clearAt [g,(false::i),packetWord (m) ([]),[],q,[],[],[],[],[],[],[],s,[],[],[],[],[]] (m) ([]::z::o::t::u::v::j::x::r) (lenm)
  have h13 := fetchAt (i:=2) (j:=5) (F:=fun U V => g::(false::i)::U::[]::q::V::[]::[]::[]::[]::[]::[]::s::[]::[]::[]::[]::[]::[]::[]::z::o::t::u::v::j::x::r)
    ⟨fun V => ⟨[g,(false::i)],[]::q::V::[]::[]::[]::[]::[]::[]::s::[]::[]::[]::[]::[]::[]::[]::z::o::t::u::v::j::x::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,(false::i),U,[],q],[]::[]::[]::[]::[]::[]::s::[]::[]::[]::[]::[]::[]::[]::z::o::t::u::v::j::x::r,rfl,fun _ => rfl⟩⟩ (m) ([]) (lenm)
  have h14 := saveAt (i:=24) (j:=2) (F:=fun U V => g::(false::i)::V::[]::q::m::[]::[]::[]::[]::[]::[]::s::[]::[]::[]::[]::[]::[]::[]::z::o::t::u::U::j::x::r)
    ⟨fun V => ⟨[g,(false::i),V,[],q,m,[],[],[],[],[],[],s,[],[],[],[],[],[],[],z,o,t,u],j::x::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,(false::i)],[]::q::m::[]::[]::[]::[]::[]::[]::s::[]::[]::[]::[]::[]::[]::[]::z::o::t::u::U::j::x::r,rfl,fun _ => rfl⟩⟩ (v) ([]) (lenv)
  have h15 := clearAt [g,(false::i),packetWord (v) ([]),[],q,m,[],[],[],[],[],[],s,[],[],[],[],[],[],[],z,o,t,u] (v) (j::x::r) (lenv)
  have h16 := fetchAt (i:=2) (j:=18) (F:=fun U V => g::(false::i)::U::[]::q::m::[]::[]::[]::[]::[]::[]::s::[]::[]::[]::[]::[]::V::[]::z::o::t::u::[]::j::x::r)
    ⟨fun V => ⟨[g,(false::i)],[]::q::m::[]::[]::[]::[]::[]::[]::s::[]::[]::[]::[]::[]::V::[]::z::o::t::u::[]::j::x::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,(false::i),U,[],q,m,[],[],[],[],[],[],s,[],[],[],[],[]],[]::z::o::t::u::[]::j::x::r,rfl,fun _ => rfl⟩⟩ (v) ([]) (lenv)
  exact h0.next (h1.next (h2.next (h3.next (h4.next (h5.next (h6.next (h7.next (h8.next (h9.next (h10.next (h11.next (h12.next (h13.next (h14.next (h15.next (h16))))))))))))))))
#print axioms layoutAOk
end SatReview.Gen.Hist.VM.Flow

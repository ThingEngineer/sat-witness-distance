import FlowlayoutA
namespace SatReview.Gen.Hist.VM.Flow
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial
def layoutBCode := spill 4 2 ;; wipe 4 ;; fetch 2 24 ;; spill 12 2 ;; wipe 12 ;; fetch 2 19 ;; spill 25 2 ;; wipe 25 ;; fetch 2 9 ;; spill 5 2 ;; wipe 5 ;; fetch 2 25
def layoutB : Piece := ⟨layoutBCode.code,Forge.price layoutBCode⟩
def layoutBInput (g i q m s v z o t u j x : Bits) (r : Bank) :=
  g::i::[]::[]::q::m::[]::[]::[]::[]::[]::[]::s::[]::[]::[]::[]::[]::v::[]::z::o::t::u::[]::j::x::r
theorem layoutBOk (g i q m s v z o t u j x : Bits) (r : Bank) :
    Executes layoutB (layoutBInput g i q m s v z o t u j x r)
      (g::i::[]::[]::[]::[]::[]::[]::[]::j::[]::[]::[]::[]::[]::[]::[]::[]::v::s::z::o::t::u::q::m::x::r) := by
  let bank0 := layoutBInput g i q m s v z o t u j x r
  let d := mass bank0
  have lenq : q.length ≤ d := by
    apply field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lens : s.length ≤ d := by
    apply field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenj : j.length ≤ d := by
    apply field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenm : m.length ≤ d := by
    apply field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  apply charge (p:=layoutBCode)
  have h0 := saveAt (i:=4) (j:=2) (F:=fun U V => g::i::V::[]::U::m::[]::[]::[]::[]::[]::[]::s::[]::[]::[]::[]::[]::v::[]::z::o::t::u::[]::j::x::r)
    ⟨fun V => ⟨[g,i,V,[]],m::[]::[]::[]::[]::[]::[]::s::[]::[]::[]::[]::[]::v::[]::z::o::t::u::[]::j::x::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i],[]::U::m::[]::[]::[]::[]::[]::[]::s::[]::[]::[]::[]::[]::v::[]::z::o::t::u::[]::j::x::r,rfl,fun _ => rfl⟩⟩ (q) ([]) (lenq)
  have h1 := clearAt [g,i,packetWord (q) ([]),[]] (q) (m::[]::[]::[]::[]::[]::[]::s::[]::[]::[]::[]::[]::v::[]::z::o::t::u::[]::j::x::r) (lenq)
  have h2 := fetchAt (i:=2) (j:=24) (F:=fun U V => g::i::U::[]::[]::m::[]::[]::[]::[]::[]::[]::s::[]::[]::[]::[]::[]::v::[]::z::o::t::u::V::j::x::r)
    ⟨fun V => ⟨[g,i],[]::[]::m::[]::[]::[]::[]::[]::[]::s::[]::[]::[]::[]::[]::v::[]::z::o::t::u::V::j::x::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i,U,[],[],m,[],[],[],[],[],[],s,[],[],[],[],[],v,[],z,o,t,u],j::x::r,rfl,fun _ => rfl⟩⟩ (q) ([]) (lenq)
  have h3 := saveAt (i:=12) (j:=2) (F:=fun U V => g::i::V::[]::[]::m::[]::[]::[]::[]::[]::[]::U::[]::[]::[]::[]::[]::v::[]::z::o::t::u::q::j::x::r)
    ⟨fun V => ⟨[g,i,V,[],[],m,[],[],[],[],[],[]],[]::[]::[]::[]::[]::v::[]::z::o::t::u::q::j::x::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i],[]::[]::m::[]::[]::[]::[]::[]::[]::U::[]::[]::[]::[]::[]::v::[]::z::o::t::u::q::j::x::r,rfl,fun _ => rfl⟩⟩ (s) ([]) (lens)
  have h4 := clearAt [g,i,packetWord (s) ([]),[],[],m,[],[],[],[],[],[]] (s) ([]::[]::[]::[]::[]::v::[]::z::o::t::u::q::j::x::r) (lens)
  have h5 := fetchAt (i:=2) (j:=19) (F:=fun U V => g::i::U::[]::[]::m::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::v::V::z::o::t::u::q::j::x::r)
    ⟨fun V => ⟨[g,i],[]::[]::m::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::v::V::z::o::t::u::q::j::x::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i,U,[],[],m,[],[],[],[],[],[],[],[],[],[],[],[],v],z::o::t::u::q::j::x::r,rfl,fun _ => rfl⟩⟩ (s) ([]) (lens)
  have h6 := saveAt (i:=25) (j:=2) (F:=fun U V => g::i::V::[]::[]::m::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::v::s::z::o::t::u::q::U::x::r)
    ⟨fun V => ⟨[g,i,V,[],[],m,[],[],[],[],[],[],[],[],[],[],[],[],v,s,z,o,t,u,q],x::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i],[]::[]::m::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::v::s::z::o::t::u::q::U::x::r,rfl,fun _ => rfl⟩⟩ (j) ([]) (lenj)
  have h7 := clearAt [g,i,packetWord (j) ([]),[],[],m,[],[],[],[],[],[],[],[],[],[],[],[],v,s,z,o,t,u,q] (j) (x::r) (lenj)
  have h8 := fetchAt (i:=2) (j:=9) (F:=fun U V => g::i::U::[]::[]::m::[]::[]::[]::V::[]::[]::[]::[]::[]::[]::[]::[]::v::s::z::o::t::u::q::[]::x::r)
    ⟨fun V => ⟨[g,i],[]::[]::m::[]::[]::[]::V::[]::[]::[]::[]::[]::[]::[]::[]::v::s::z::o::t::u::q::[]::x::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i,U,[],[],m,[],[],[]],[]::[]::[]::[]::[]::[]::[]::[]::v::s::z::o::t::u::q::[]::x::r,rfl,fun _ => rfl⟩⟩ (j) ([]) (lenj)
  have h9 := saveAt (i:=5) (j:=2) (F:=fun U V => g::i::V::[]::[]::U::[]::[]::[]::j::[]::[]::[]::[]::[]::[]::[]::[]::v::s::z::o::t::u::q::[]::x::r)
    ⟨fun V => ⟨[g,i,V,[],[]],[]::[]::[]::j::[]::[]::[]::[]::[]::[]::[]::[]::v::s::z::o::t::u::q::[]::x::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i],[]::[]::U::[]::[]::[]::j::[]::[]::[]::[]::[]::[]::[]::[]::v::s::z::o::t::u::q::[]::x::r,rfl,fun _ => rfl⟩⟩ (m) ([]) (lenm)
  have h10 := clearAt [g,i,packetWord (m) ([]),[],[]] (m) ([]::[]::[]::j::[]::[]::[]::[]::[]::[]::[]::[]::v::s::z::o::t::u::q::[]::x::r) (lenm)
  have h11 := fetchAt (i:=2) (j:=25) (F:=fun U V => g::i::U::[]::[]::[]::[]::[]::[]::j::[]::[]::[]::[]::[]::[]::[]::[]::v::s::z::o::t::u::q::V::x::r)
    ⟨fun V => ⟨[g,i],[]::[]::[]::[]::[]::[]::j::[]::[]::[]::[]::[]::[]::[]::[]::v::s::z::o::t::u::q::V::x::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i,U,[],[],[],[],[],[],j,[],[],[],[],[],[],[],[],v,s,z,o,t,u,q],x::r,rfl,fun _ => rfl⟩⟩ (m) ([]) (lenm)
  exact h0.next (h1.next (h2.next (h3.next (h4.next (h5.next (h6.next (h7.next (h8.next (h9.next (h10.next (h11)))))))))))
#print axioms layoutBOk
end SatReview.Gen.Hist.VM.Flow

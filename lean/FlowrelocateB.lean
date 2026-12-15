import FlowrelocateA
namespace SatReview.Gen.Hist.VM.Flow
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial
def relocateBCode := spill 10 2 ;; wipe 10 ;; fetch 2 0 ;; spill 11 2 ;; wipe 11 ;; fetch 2 1 ;; spill 12 2 ;; wipe 12 ;; fetch 2 4 ;; spill 13 2 ;; wipe 13 ;; fetch 2 5
def relocateB : Piece := ⟨relocateBCode.code,Forge.price relocateBCode⟩
def relocateBInput (g i z o x m b t u v j : Bits) (r : Bank) :=
  []::[]::[]::[]::[]::[]::[]::[]::[]::[]::g::i::z::o::[]::[]::[]::x::m::b::[]::[]::t::u::v::j::x::r
theorem relocateBOk (g i z o x m b t u v j : Bits) (r : Bank) :
    Executes relocateB (relocateBInput g i z o x m b t u v j r)
      (g::i::[]::[]::z::o::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::x::m::b::[]::[]::t::u::v::j::x::r) := by
  let bank0 := relocateBInput g i z o x m b t u v j r
  let d := mass bank0
  have leng : g.length ≤ d := by
    apply field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have leni : i.length ≤ d := by
    apply field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenz : z.length ≤ d := by
    apply field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have leno : o.length ≤ d := by
    apply field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  apply charge (p:=relocateBCode)
  have h0 := saveAt (i:=10) (j:=2) (F:=fun U V => []::[]::V::[]::[]::[]::[]::[]::[]::[]::U::i::z::o::[]::[]::[]::x::m::b::[]::[]::t::u::v::j::x::r)
    ⟨fun V => ⟨[[],[],V,[],[],[],[],[],[],[]],i::z::o::[]::[]::[]::x::m::b::[]::[]::t::u::v::j::x::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[]],[]::[]::[]::[]::[]::[]::[]::U::i::z::o::[]::[]::[]::x::m::b::[]::[]::t::u::v::j::x::r,rfl,fun _ => rfl⟩⟩ (g) ([]) (leng)
  have h1 := clearAt [[],[],packetWord (g) ([]),[],[],[],[],[],[],[]] (g) (i::z::o::[]::[]::[]::x::m::b::[]::[]::t::u::v::j::x::r) (leng)
  have h2 := fetchAt (i:=2) (j:=0) (F:=fun U V => V::[]::U::[]::[]::[]::[]::[]::[]::[]::[]::i::z::o::[]::[]::[]::x::m::b::[]::[]::t::u::v::j::x::r)
    ⟨fun V => ⟨[V,[]],[]::[]::[]::[]::[]::[]::[]::[]::i::z::o::[]::[]::[]::x::m::b::[]::[]::t::u::v::j::x::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[],[]::U::[]::[]::[]::[]::[]::[]::[]::[]::i::z::o::[]::[]::[]::x::m::b::[]::[]::t::u::v::j::x::r,rfl,fun _ => rfl⟩⟩ (g) ([]) (leng)
  have h3 := saveAt (i:=11) (j:=2) (F:=fun U V => g::[]::V::[]::[]::[]::[]::[]::[]::[]::[]::U::z::o::[]::[]::[]::x::m::b::[]::[]::t::u::v::j::x::r)
    ⟨fun V => ⟨[g,[],V,[],[],[],[],[],[],[],[]],z::o::[]::[]::[]::x::m::b::[]::[]::t::u::v::j::x::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,[]],[]::[]::[]::[]::[]::[]::[]::[]::U::z::o::[]::[]::[]::x::m::b::[]::[]::t::u::v::j::x::r,rfl,fun _ => rfl⟩⟩ (i) ([]) (leni)
  have h4 := clearAt [g,[],packetWord (i) ([]),[],[],[],[],[],[],[],[]] (i) (z::o::[]::[]::[]::x::m::b::[]::[]::t::u::v::j::x::r) (leni)
  have h5 := fetchAt (i:=2) (j:=1) (F:=fun U V => g::V::U::[]::[]::[]::[]::[]::[]::[]::[]::[]::z::o::[]::[]::[]::x::m::b::[]::[]::t::u::v::j::x::r)
    ⟨fun V => ⟨[g,V],[]::[]::[]::[]::[]::[]::[]::[]::[]::z::o::[]::[]::[]::x::m::b::[]::[]::t::u::v::j::x::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g],U::[]::[]::[]::[]::[]::[]::[]::[]::[]::z::o::[]::[]::[]::x::m::b::[]::[]::t::u::v::j::x::r,rfl,fun _ => rfl⟩⟩ (i) ([]) (leni)
  have h6 := saveAt (i:=12) (j:=2) (F:=fun U V => g::i::V::[]::[]::[]::[]::[]::[]::[]::[]::[]::U::o::[]::[]::[]::x::m::b::[]::[]::t::u::v::j::x::r)
    ⟨fun V => ⟨[g,i,V,[],[],[],[],[],[],[],[],[]],o::[]::[]::[]::x::m::b::[]::[]::t::u::v::j::x::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i],[]::[]::[]::[]::[]::[]::[]::[]::[]::U::o::[]::[]::[]::x::m::b::[]::[]::t::u::v::j::x::r,rfl,fun _ => rfl⟩⟩ (z) ([]) (lenz)
  have h7 := clearAt [g,i,packetWord (z) ([]),[],[],[],[],[],[],[],[],[]] (z) (o::[]::[]::[]::x::m::b::[]::[]::t::u::v::j::x::r) (lenz)
  have h8 := fetchAt (i:=2) (j:=4) (F:=fun U V => g::i::U::[]::V::[]::[]::[]::[]::[]::[]::[]::[]::o::[]::[]::[]::x::m::b::[]::[]::t::u::v::j::x::r)
    ⟨fun V => ⟨[g,i],[]::V::[]::[]::[]::[]::[]::[]::[]::[]::o::[]::[]::[]::x::m::b::[]::[]::t::u::v::j::x::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i,U,[]],[]::[]::[]::[]::[]::[]::[]::[]::o::[]::[]::[]::x::m::b::[]::[]::t::u::v::j::x::r,rfl,fun _ => rfl⟩⟩ (z) ([]) (lenz)
  have h9 := saveAt (i:=13) (j:=2) (F:=fun U V => g::i::V::[]::z::[]::[]::[]::[]::[]::[]::[]::[]::U::[]::[]::[]::x::m::b::[]::[]::t::u::v::j::x::r)
    ⟨fun V => ⟨[g,i,V,[],z,[],[],[],[],[],[],[],[]],[]::[]::[]::x::m::b::[]::[]::t::u::v::j::x::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i],[]::z::[]::[]::[]::[]::[]::[]::[]::[]::U::[]::[]::[]::x::m::b::[]::[]::t::u::v::j::x::r,rfl,fun _ => rfl⟩⟩ (o) ([]) (leno)
  have h10 := clearAt [g,i,packetWord (o) ([]),[],z,[],[],[],[],[],[],[],[]] (o) ([]::[]::[]::x::m::b::[]::[]::t::u::v::j::x::r) (leno)
  have h11 := fetchAt (i:=2) (j:=5) (F:=fun U V => g::i::U::[]::z::V::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::x::m::b::[]::[]::t::u::v::j::x::r)
    ⟨fun V => ⟨[g,i],[]::z::V::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::x::m::b::[]::[]::t::u::v::j::x::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i,U,[],z],[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::x::m::b::[]::[]::t::u::v::j::x::r,rfl,fun _ => rfl⟩⟩ (o) ([]) (leno)
  exact h0.next (h1.next (h2.next (h3.next (h4.next (h5.next (h6.next (h7.next (h8.next (h9.next (h10.next (h11)))))))))))
#print axioms relocateBOk
end SatReview.Gen.Hist.VM.Flow

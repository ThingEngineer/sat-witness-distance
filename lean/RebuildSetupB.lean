import RebuildSetupA
namespace SatReview.Gen.Hist.VM.Rebuild
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def SetupBCode := spill 22 2 ;; wipe 22 ;; fetch 2 17 ;; spill 23 2 ;; wipe 23 ;; fetch 2 10 ;; spill 26 2 ;; wipe 26 ;; fetch 2 11 ;; spill 3 2 ;; wipe 3 ;; fetch 2 18
def SetupB : Flow.Piece := ⟨SetupBCode.code,Forge.price SetupBCode⟩
def SetupBInput (g i body z o t u m x j : Bits) (r : Bank) :=
  g::i::[]::body::z::o::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::t::u::[]::m::x::j::r
theorem SetupBOk (g i body z o t u m x j : Bits) (r : Bank) :
    Executes SetupB (SetupBInput g i body z o t u m x j r)
      (g::i::[]::[]::z::o::[]::[]::[]::[]::u::x::[]::[]::[]::[]::[]::t::body::[]::[]::[]::[]::[]::[]::m::[]::j::r) := by
  let bank0 := SetupBInput g i body z o t u m x j r
  let d := Flow.mass bank0
  have lent : t.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenu : u.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenx : x.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenbody : body.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  apply Flow.charge (p:=SetupBCode)
  have h0 := saveAt (i:=22) (j:=2) (F:=fun U V => g::i::V::body::z::o::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::U::u::[]::m::x::j::r)
    ⟨fun V => ⟨[g,i,V,body,z,o,[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]],u::[]::m::x::j::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i],body::z::o::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::U::u::[]::m::x::j::r,rfl,fun _ => rfl⟩⟩ (t) ([]) (lent)
  have h1 := clearAt [g,i,packetWord (t) ([]),body,z,o,[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] (t) (u::[]::m::x::j::r) (lent)
  have h2 := fetchAt (i:=2) (j:=17) (F:=fun U V => g::i::U::body::z::o::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::V::[]::[]::[]::[]::[]::u::[]::m::x::j::r)
    ⟨fun V => ⟨[g,i],body::z::o::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::V::[]::[]::[]::[]::[]::u::[]::m::x::j::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i,U,body,z,o,[],[],[],[],[],[],[],[],[],[],[]],[]::[]::[]::[]::[]::u::[]::m::x::j::r,rfl,fun _ => rfl⟩⟩ (t) ([]) (lent)
  have h3 := saveAt (i:=23) (j:=2) (F:=fun U V => g::i::V::body::z::o::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::t::[]::[]::[]::[]::[]::U::[]::m::x::j::r)
    ⟨fun V => ⟨[g,i,V,body,z,o,[],[],[],[],[],[],[],[],[],[],[],t,[],[],[],[],[]],[]::m::x::j::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i],body::z::o::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::t::[]::[]::[]::[]::[]::U::[]::m::x::j::r,rfl,fun _ => rfl⟩⟩ (u) ([]) (lenu)
  have h4 := clearAt [g,i,packetWord (u) ([]),body,z,o,[],[],[],[],[],[],[],[],[],[],[],t,[],[],[],[],[]] (u) ([]::m::x::j::r) (lenu)
  have h5 := fetchAt (i:=2) (j:=10) (F:=fun U V => g::i::U::body::z::o::[]::[]::[]::[]::V::[]::[]::[]::[]::[]::[]::t::[]::[]::[]::[]::[]::[]::[]::m::x::j::r)
    ⟨fun V => ⟨[g,i],body::z::o::[]::[]::[]::[]::V::[]::[]::[]::[]::[]::[]::t::[]::[]::[]::[]::[]::[]::[]::m::x::j::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i,U,body,z,o,[],[],[],[]],[]::[]::[]::[]::[]::[]::t::[]::[]::[]::[]::[]::[]::[]::m::x::j::r,rfl,fun _ => rfl⟩⟩ (u) ([]) (lenu)
  have h6 := saveAt (i:=26) (j:=2) (F:=fun U V => g::i::V::body::z::o::[]::[]::[]::[]::u::[]::[]::[]::[]::[]::[]::t::[]::[]::[]::[]::[]::[]::[]::m::U::j::r)
    ⟨fun V => ⟨[g,i,V,body,z,o,[],[],[],[],u,[],[],[],[],[],[],t,[],[],[],[],[],[],[],m],j::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i],body::z::o::[]::[]::[]::[]::u::[]::[]::[]::[]::[]::[]::t::[]::[]::[]::[]::[]::[]::[]::m::U::j::r,rfl,fun _ => rfl⟩⟩ (x) ([]) (lenx)
  have h7 := clearAt [g,i,packetWord (x) ([]),body,z,o,[],[],[],[],u,[],[],[],[],[],[],t,[],[],[],[],[],[],[],m] (x) (j::r) (lenx)
  have h8 := fetchAt (i:=2) (j:=11) (F:=fun U V => g::i::U::body::z::o::[]::[]::[]::[]::u::V::[]::[]::[]::[]::[]::t::[]::[]::[]::[]::[]::[]::[]::m::[]::j::r)
    ⟨fun V => ⟨[g,i],body::z::o::[]::[]::[]::[]::u::V::[]::[]::[]::[]::[]::t::[]::[]::[]::[]::[]::[]::[]::m::[]::j::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i,U,body,z,o,[],[],[],[],u],[]::[]::[]::[]::[]::t::[]::[]::[]::[]::[]::[]::[]::m::[]::j::r,rfl,fun _ => rfl⟩⟩ (x) ([]) (lenx)
  have h9 := saveAt (i:=3) (j:=2) (F:=fun U V => g::i::V::U::z::o::[]::[]::[]::[]::u::x::[]::[]::[]::[]::[]::t::[]::[]::[]::[]::[]::[]::[]::m::[]::j::r)
    ⟨fun V => ⟨[g,i,V],z::o::[]::[]::[]::[]::u::x::[]::[]::[]::[]::[]::t::[]::[]::[]::[]::[]::[]::[]::m::[]::j::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i],U::z::o::[]::[]::[]::[]::u::x::[]::[]::[]::[]::[]::t::[]::[]::[]::[]::[]::[]::[]::m::[]::j::r,rfl,fun _ => rfl⟩⟩ (body) ([]) (lenbody)
  have h10 := clearAt [g,i,packetWord (body) ([])] (body) (z::o::[]::[]::[]::[]::u::x::[]::[]::[]::[]::[]::t::[]::[]::[]::[]::[]::[]::[]::m::[]::j::r) (lenbody)
  have h11 := fetchAt (i:=2) (j:=18) (F:=fun U V => g::i::U::[]::z::o::[]::[]::[]::[]::u::x::[]::[]::[]::[]::[]::t::V::[]::[]::[]::[]::[]::[]::m::[]::j::r)
    ⟨fun V => ⟨[g,i],[]::z::o::[]::[]::[]::[]::u::x::[]::[]::[]::[]::[]::t::V::[]::[]::[]::[]::[]::[]::m::[]::j::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i,U,[],z,o,[],[],[],[],u,x,[],[],[],[],[],t],[]::[]::[]::[]::[]::[]::m::[]::j::r,rfl,fun _ => rfl⟩⟩ (body) ([]) (lenbody)
  exact h0.next (h1.next (h2.next (h3.next (h4.next (h5.next (h6.next (h7.next (h8.next (h9.next (h10.next (h11)))))))))))
#print axioms SetupBOk
end SatReview.Gen.Hist.VM.Rebuild

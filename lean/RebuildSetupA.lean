import CrossProgram
namespace SatReview.Gen.Hist.VM.Rebuild
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def SetupACode := spill 10 2 ;; wipe 10 ;; fetch 2 0 ;; spill 11 2 ;; wipe 11 ;; fetch 2 1 ;; spill 20 2 ;; wipe 20 ;; fetch 2 4 ;; spill 21 2 ;; wipe 21 ;; fetch 2 5
def SetupA : Flow.Piece := ⟨SetupACode.code,Forge.price SetupACode⟩
def SetupAInput (body g i z o t u m x j : Bits) (r : Bank) :=
  []::[]::[]::body::[]::[]::[]::[]::[]::[]::g::i::[]::[]::[]::[]::[]::[]::[]::[]::z::o::t::u::[]::m::x::j::r
theorem SetupAOk (body g i z o t u m x j : Bits) (r : Bank) :
    Executes SetupA (SetupAInput body g i z o t u m x j r)
      (g::i::[]::body::z::o::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::t::u::[]::m::x::j::r) := by
  let bank0 := SetupAInput body g i z o t u m x j r
  let d := Flow.mass bank0
  have leng : g.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have leni : i.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenz : z.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have leno : o.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  apply Flow.charge (p:=SetupACode)
  have h0 := saveAt (i:=10) (j:=2) (F:=fun U V => []::[]::V::body::[]::[]::[]::[]::[]::[]::U::i::[]::[]::[]::[]::[]::[]::[]::[]::z::o::t::u::[]::m::x::j::r)
    ⟨fun V => ⟨[[],[],V,body,[],[],[],[],[],[]],i::[]::[]::[]::[]::[]::[]::[]::[]::z::o::t::u::[]::m::x::j::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[]],body::[]::[]::[]::[]::[]::[]::U::i::[]::[]::[]::[]::[]::[]::[]::[]::z::o::t::u::[]::m::x::j::r,rfl,fun _ => rfl⟩⟩ (g) ([]) (leng)
  have h1 := clearAt [[],[],packetWord (g) ([]),body,[],[],[],[],[],[]] (g) (i::[]::[]::[]::[]::[]::[]::[]::[]::z::o::t::u::[]::m::x::j::r) (leng)
  have h2 := fetchAt (i:=2) (j:=0) (F:=fun U V => V::[]::U::body::[]::[]::[]::[]::[]::[]::[]::i::[]::[]::[]::[]::[]::[]::[]::[]::z::o::t::u::[]::m::x::j::r)
    ⟨fun V => ⟨[V,[]],body::[]::[]::[]::[]::[]::[]::[]::i::[]::[]::[]::[]::[]::[]::[]::[]::z::o::t::u::[]::m::x::j::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[],[]::U::body::[]::[]::[]::[]::[]::[]::[]::i::[]::[]::[]::[]::[]::[]::[]::[]::z::o::t::u::[]::m::x::j::r,rfl,fun _ => rfl⟩⟩ (g) ([]) (leng)
  have h3 := saveAt (i:=11) (j:=2) (F:=fun U V => g::[]::V::body::[]::[]::[]::[]::[]::[]::[]::U::[]::[]::[]::[]::[]::[]::[]::[]::z::o::t::u::[]::m::x::j::r)
    ⟨fun V => ⟨[g,[],V,body,[],[],[],[],[],[],[]],[]::[]::[]::[]::[]::[]::[]::[]::z::o::t::u::[]::m::x::j::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,[]],body::[]::[]::[]::[]::[]::[]::[]::U::[]::[]::[]::[]::[]::[]::[]::[]::z::o::t::u::[]::m::x::j::r,rfl,fun _ => rfl⟩⟩ (i) ([]) (leni)
  have h4 := clearAt [g,[],packetWord (i) ([]),body,[],[],[],[],[],[],[]] (i) ([]::[]::[]::[]::[]::[]::[]::[]::z::o::t::u::[]::m::x::j::r) (leni)
  have h5 := fetchAt (i:=2) (j:=1) (F:=fun U V => g::V::U::body::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::z::o::t::u::[]::m::x::j::r)
    ⟨fun V => ⟨[g,V],body::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::z::o::t::u::[]::m::x::j::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g],U::body::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::z::o::t::u::[]::m::x::j::r,rfl,fun _ => rfl⟩⟩ (i) ([]) (leni)
  have h6 := saveAt (i:=20) (j:=2) (F:=fun U V => g::i::V::body::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::U::o::t::u::[]::m::x::j::r)
    ⟨fun V => ⟨[g,i,V,body,[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]],o::t::u::[]::m::x::j::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i],body::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::U::o::t::u::[]::m::x::j::r,rfl,fun _ => rfl⟩⟩ (z) ([]) (lenz)
  have h7 := clearAt [g,i,packetWord (z) ([]),body,[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] (z) (o::t::u::[]::m::x::j::r) (lenz)
  have h8 := fetchAt (i:=2) (j:=4) (F:=fun U V => g::i::U::body::V::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::o::t::u::[]::m::x::j::r)
    ⟨fun V => ⟨[g,i],body::V::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::o::t::u::[]::m::x::j::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i,U,body],[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::o::t::u::[]::m::x::j::r,rfl,fun _ => rfl⟩⟩ (z) ([]) (lenz)
  have h9 := saveAt (i:=21) (j:=2) (F:=fun U V => g::i::V::body::z::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::U::t::u::[]::m::x::j::r)
    ⟨fun V => ⟨[g,i,V,body,z,[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]],t::u::[]::m::x::j::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i],body::z::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::U::t::u::[]::m::x::j::r,rfl,fun _ => rfl⟩⟩ (o) ([]) (leno)
  have h10 := clearAt [g,i,packetWord (o) ([]),body,z,[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] (o) (t::u::[]::m::x::j::r) (leno)
  have h11 := fetchAt (i:=2) (j:=5) (F:=fun U V => g::i::U::body::z::V::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::t::u::[]::m::x::j::r)
    ⟨fun V => ⟨[g,i],body::z::V::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::t::u::[]::m::x::j::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i,U,body,z],[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::t::u::[]::m::x::j::r,rfl,fun _ => rfl⟩⟩ (o) ([]) (leno)
  exact h0.next (h1.next (h2.next (h3.next (h4.next (h5.next (h6.next (h7.next (h8.next (h9.next (h10.next (h11)))))))))))
#print axioms SetupAOk
end SatReview.Gen.Hist.VM.Rebuild

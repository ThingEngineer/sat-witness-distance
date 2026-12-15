import AddressingFacts
namespace SatReview.Gen.Hist.VM.Duplex
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def SaveCode := spill 6 2 ;; wipe 6 ;; fetch 2 13 ;; spill 7 2 ;; wipe 7 ;; fetch 2 14 ;; spill 8 2 ;; wipe 8 ;; fetch 2 15
def Save : Flow.Piece := ⟨SaveCode.code,Forge.price SaveCode⟩
def SaveInput (g i x z k c t n y u : Bits) (r : Bank) :=
  g::i::[]::[]::x::[]::z::k::c::t::n::y::u::[]::[]::[]::[]::[]::[]::r
theorem SaveOk (g i x z k c t n y u : Bits) (r : Bank) :
    Executes Save (SaveInput g i x z k c t n y u r)
      (g::i::[]::[]::x::[]::[]::[]::[]::t::n::y::u::z::k::c::[]::[]::[]::r) := by
  let bank0 := SaveInput g i x z k c t n y u r
  let d := Flow.mass bank0
  have lenz : z.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenk : k.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenc : c.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  apply Flow.charge (p:=SaveCode)
  have h0 := saveAt (i:=6) (j:=2) (F:=fun U V => g::i::V::[]::x::[]::U::k::c::t::n::y::u::[]::[]::[]::[]::[]::[]::r)
    ⟨fun V => ⟨[g,i,V,[],x,[]],k::c::t::n::y::u::[]::[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i],[]::x::[]::U::k::c::t::n::y::u::[]::[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩⟩ (z) ([]) (lenz)
  have h1 := clearAt [g,i,packetWord (z) ([]),[],x,[]] (z) (k::c::t::n::y::u::[]::[]::[]::[]::[]::[]::r) (lenz)
  have h2 := fetchAt (i:=2) (j:=13) (F:=fun U V => g::i::U::[]::x::[]::[]::k::c::t::n::y::u::V::[]::[]::[]::[]::[]::r)
    ⟨fun V => ⟨[g,i],[]::x::[]::[]::k::c::t::n::y::u::V::[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i,U,[],x,[],[],k,c,t,n,y,u],[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩⟩ (z) ([]) (lenz)
  have h3 := saveAt (i:=7) (j:=2) (F:=fun U V => g::i::V::[]::x::[]::[]::U::c::t::n::y::u::z::[]::[]::[]::[]::[]::r)
    ⟨fun V => ⟨[g,i,V,[],x,[],[]],c::t::n::y::u::z::[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i],[]::x::[]::[]::U::c::t::n::y::u::z::[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩⟩ (k) ([]) (lenk)
  have h4 := clearAt [g,i,packetWord (k) ([]),[],x,[],[]] (k) (c::t::n::y::u::z::[]::[]::[]::[]::[]::r) (lenk)
  have h5 := fetchAt (i:=2) (j:=14) (F:=fun U V => g::i::U::[]::x::[]::[]::[]::c::t::n::y::u::z::V::[]::[]::[]::[]::r)
    ⟨fun V => ⟨[g,i],[]::x::[]::[]::[]::c::t::n::y::u::z::V::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i,U,[],x,[],[],[],c,t,n,y,u,z],[]::[]::[]::[]::r,rfl,fun _ => rfl⟩⟩ (k) ([]) (lenk)
  have h6 := saveAt (i:=8) (j:=2) (F:=fun U V => g::i::V::[]::x::[]::[]::[]::U::t::n::y::u::z::k::[]::[]::[]::[]::r)
    ⟨fun V => ⟨[g,i,V,[],x,[],[],[]],t::n::y::u::z::k::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i],[]::x::[]::[]::[]::U::t::n::y::u::z::k::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩⟩ (c) ([]) (lenc)
  have h7 := clearAt [g,i,packetWord (c) ([]),[],x,[],[],[]] (c) (t::n::y::u::z::k::[]::[]::[]::[]::r) (lenc)
  have h8 := fetchAt (i:=2) (j:=15) (F:=fun U V => g::i::U::[]::x::[]::[]::[]::[]::t::n::y::u::z::k::V::[]::[]::[]::r)
    ⟨fun V => ⟨[g,i],[]::x::[]::[]::[]::[]::t::n::y::u::z::k::V::[]::[]::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i,U,[],x,[],[],[],[],t,n,y,u,z,k],[]::[]::[]::r,rfl,fun _ => rfl⟩⟩ (c) ([]) (lenc)
  exact h0.next (h1.next (h2.next (h3.next (h4.next (h5.next (h6.next (h7.next (h8))))))))
#print axioms SaveOk
end SatReview.Gen.Hist.VM.Duplex

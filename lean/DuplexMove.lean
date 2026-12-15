import DuplexStore
namespace SatReview.Gen.Hist.VM.Duplex
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def MoveCode := spill 4 2 ;; wipe 4 ;; fetch 2 13 ;; spill 7 2 ;; wipe 7 ;; fetch 2 14 ;; spill 12 2 ;; wipe 12 ;; fetch 2 4 ;; spill 18 2 ;; wipe 18 ;; fetch 2 6 ;; spill 19 2 ;; wipe 19 ;; fetch 2 5
def Move : Flow.Piece := ⟨MoveCode.code,Forge.price MoveCode⟩
def MoveInput (g i x k c t n y u p o : Bits) (r : Bank) :=
  g::i::[]::[]::x::[]::[]::k::c::t::n::y::u::[]::[]::[]::[]::[]::p::o::r
theorem MoveOk (g i x k c t n y u p o : Bits) (r : Bank) :
    Executes Move (MoveInput g i x k c t n y u p o r)
      (g::i::[]::[]::u::o::p::[]::c::t::n::y::[]::x::k::[]::[]::[]::[]::[]::r) := by
  let bank0 := MoveInput g i x k c t n y u p o r
  let d := Flow.mass bank0
  have lenx : x.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenk : k.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenu : u.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenp : p.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have leno : o.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  apply Flow.charge (p:=MoveCode)
  have h0 := saveAt (i:=4) (j:=2) (F:=fun U V => g::i::V::[]::U::[]::[]::k::c::t::n::y::u::[]::[]::[]::[]::[]::p::o::r)
    ⟨fun V => ⟨[g,i,V,[]],[]::[]::k::c::t::n::y::u::[]::[]::[]::[]::[]::p::o::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i],[]::U::[]::[]::k::c::t::n::y::u::[]::[]::[]::[]::[]::p::o::r,rfl,fun _ => rfl⟩⟩ (x) ([]) (lenx)
  have h1 := clearAt [g,i,packetWord (x) ([]),[]] (x) ([]::[]::k::c::t::n::y::u::[]::[]::[]::[]::[]::p::o::r) (lenx)
  have h2 := fetchAt (i:=2) (j:=13) (F:=fun U V => g::i::U::[]::[]::[]::[]::k::c::t::n::y::u::V::[]::[]::[]::[]::p::o::r)
    ⟨fun V => ⟨[g,i],[]::[]::[]::[]::k::c::t::n::y::u::V::[]::[]::[]::[]::p::o::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i,U,[],[],[],[],k,c,t,n,y,u],[]::[]::[]::[]::p::o::r,rfl,fun _ => rfl⟩⟩ (x) ([]) (lenx)
  have h3 := saveAt (i:=7) (j:=2) (F:=fun U V => g::i::V::[]::[]::[]::[]::U::c::t::n::y::u::x::[]::[]::[]::[]::p::o::r)
    ⟨fun V => ⟨[g,i,V,[],[],[],[]],c::t::n::y::u::x::[]::[]::[]::[]::p::o::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i],[]::[]::[]::[]::U::c::t::n::y::u::x::[]::[]::[]::[]::p::o::r,rfl,fun _ => rfl⟩⟩ (k) ([]) (lenk)
  have h4 := clearAt [g,i,packetWord (k) ([]),[],[],[],[]] (k) (c::t::n::y::u::x::[]::[]::[]::[]::p::o::r) (lenk)
  have h5 := fetchAt (i:=2) (j:=14) (F:=fun U V => g::i::U::[]::[]::[]::[]::[]::c::t::n::y::u::x::V::[]::[]::[]::p::o::r)
    ⟨fun V => ⟨[g,i],[]::[]::[]::[]::[]::c::t::n::y::u::x::V::[]::[]::[]::p::o::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i,U,[],[],[],[],[],c,t,n,y,u,x],[]::[]::[]::p::o::r,rfl,fun _ => rfl⟩⟩ (k) ([]) (lenk)
  have h6 := saveAt (i:=12) (j:=2) (F:=fun U V => g::i::V::[]::[]::[]::[]::[]::c::t::n::y::U::x::k::[]::[]::[]::p::o::r)
    ⟨fun V => ⟨[g,i,V,[],[],[],[],[],c,t,n,y],x::k::[]::[]::[]::p::o::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i],[]::[]::[]::[]::[]::c::t::n::y::U::x::k::[]::[]::[]::p::o::r,rfl,fun _ => rfl⟩⟩ (u) ([]) (lenu)
  have h7 := clearAt [g,i,packetWord (u) ([]),[],[],[],[],[],c,t,n,y] (u) (x::k::[]::[]::[]::p::o::r) (lenu)
  have h8 := fetchAt (i:=2) (j:=4) (F:=fun U V => g::i::U::[]::V::[]::[]::[]::c::t::n::y::[]::x::k::[]::[]::[]::p::o::r)
    ⟨fun V => ⟨[g,i],[]::V::[]::[]::[]::c::t::n::y::[]::x::k::[]::[]::[]::p::o::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i,U,[]],[]::[]::[]::c::t::n::y::[]::x::k::[]::[]::[]::p::o::r,rfl,fun _ => rfl⟩⟩ (u) ([]) (lenu)
  have h9 := saveAt (i:=18) (j:=2) (F:=fun U V => g::i::V::[]::u::[]::[]::[]::c::t::n::y::[]::x::k::[]::[]::[]::U::o::r)
    ⟨fun V => ⟨[g,i,V,[],u,[],[],[],c,t,n,y,[],x,k,[],[],[]],o::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i],[]::u::[]::[]::[]::c::t::n::y::[]::x::k::[]::[]::[]::U::o::r,rfl,fun _ => rfl⟩⟩ (p) ([]) (lenp)
  have h10 := clearAt [g,i,packetWord (p) ([]),[],u,[],[],[],c,t,n,y,[],x,k,[],[],[]] (p) (o::r) (lenp)
  have h11 := fetchAt (i:=2) (j:=6) (F:=fun U V => g::i::U::[]::u::[]::V::[]::c::t::n::y::[]::x::k::[]::[]::[]::[]::o::r)
    ⟨fun V => ⟨[g,i],[]::u::[]::V::[]::c::t::n::y::[]::x::k::[]::[]::[]::[]::o::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i,U,[],u,[]],[]::c::t::n::y::[]::x::k::[]::[]::[]::[]::o::r,rfl,fun _ => rfl⟩⟩ (p) ([]) (lenp)
  have h12 := saveAt (i:=19) (j:=2) (F:=fun U V => g::i::V::[]::u::[]::p::[]::c::t::n::y::[]::x::k::[]::[]::[]::[]::U::r)
    ⟨fun V => ⟨[g,i,V,[],u,[],p,[],c,t,n,y,[],x,k,[],[],[],[]],r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i],[]::u::[]::p::[]::c::t::n::y::[]::x::k::[]::[]::[]::[]::U::r,rfl,fun _ => rfl⟩⟩ (o) ([]) (leno)
  have h13 := clearAt [g,i,packetWord (o) ([]),[],u,[],p,[],c,t,n,y,[],x,k,[],[],[],[]] (o) (r) (leno)
  have h14 := fetchAt (i:=2) (j:=5) (F:=fun U V => g::i::U::[]::u::V::p::[]::c::t::n::y::[]::x::k::[]::[]::[]::[]::[]::r)
    ⟨fun V => ⟨[g,i],[]::u::V::p::[]::c::t::n::y::[]::x::k::[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i,U,[],u],p::[]::c::t::n::y::[]::x::k::[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩⟩ (o) ([]) (leno)
  exact h0.next (h1.next (h2.next (h3.next (h4.next (h5.next (h6.next (h7.next (h8.next (h9.next (h10.next (h11.next (h12.next (h13.next (h14))))))))))))))
#print axioms MoveOk
end SatReview.Gen.Hist.VM.Duplex

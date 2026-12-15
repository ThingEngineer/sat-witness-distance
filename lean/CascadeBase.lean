import CascadePush
namespace SatReview.Gen.Hist.VM.Cascade
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def BaseCode := spill 18 2 ;; wipe 18 ;; fetch 2 6 ;; spill 4 2 ;; wipe 4 ;; fetch 2 14 ;; spill 7 2 ;; wipe 7 ;; fetch 2 15 ;; spill 9 2 ;; wipe 9 ;; fetch 2 16 ;; spill 10 2 ;; wipe 10 ;; fetch 2 17 ;; spill 12 2 ;; wipe 12 ;; fetch 2 13 ;; spill 11 2 ;; wipe 11 ;; fetch 2 12 ;; wipe 8 ;; put 4 false
def Base : Flow.Piece := ⟨BaseCode.code,Forge.price BaseCode⟩
def BaseInput (g i z k c t n h s o : Bits) (r : Bank) :=
  g::i::[]::[]::z::[]::[]::k::c::t::n::h::s::[]::[]::[]::[]::[]::o::r
theorem BaseOk (g i z k c t n h s o : Bits) (r : Bank) :
    Executes Base (BaseInput g i z k c t n h s o r)
      (g::i::[]::[]::(false::[])::[]::o::[]::[]::[]::[]::[]::h::s::z::k::t::n::[]::r) := by
  let bank0 := BaseInput g i z k c t n h s o r
  let d := Flow.mass bank0
  have leno : o.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenz : z.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenk : k.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lent : t.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenn : n.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lens : s.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenh : h.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenc : c.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  apply Flow.charge (p:=BaseCode)
  have h0 := saveAt (i:=18) (j:=2) (F:=fun U V => g::i::V::[]::z::[]::[]::k::c::t::n::h::s::[]::[]::[]::[]::[]::U::r)
    ⟨fun V => ⟨[g,i,V,[],z,[],[],k,c,t,n,h,s,[],[],[],[],[]],r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i],[]::z::[]::[]::k::c::t::n::h::s::[]::[]::[]::[]::[]::U::r,rfl,fun _ => rfl⟩⟩ (o) ([]) (leno)
  have h1 := clearAt [g,i,packetWord (o) ([]),[],z,[],[],k,c,t,n,h,s,[],[],[],[],[]] (o) (r) (leno)
  have h2 := fetchAt (i:=2) (j:=6) (F:=fun U V => g::i::U::[]::z::[]::V::k::c::t::n::h::s::[]::[]::[]::[]::[]::[]::r)
    ⟨fun V => ⟨[g,i],[]::z::[]::V::k::c::t::n::h::s::[]::[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i,U,[],z,[]],k::c::t::n::h::s::[]::[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩⟩ (o) ([]) (leno)
  have h3 := saveAt (i:=4) (j:=2) (F:=fun U V => g::i::V::[]::U::[]::o::k::c::t::n::h::s::[]::[]::[]::[]::[]::[]::r)
    ⟨fun V => ⟨[g,i,V,[]],[]::o::k::c::t::n::h::s::[]::[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i],[]::U::[]::o::k::c::t::n::h::s::[]::[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩⟩ (z) ([]) (lenz)
  have h4 := clearAt [g,i,packetWord (z) ([]),[]] (z) ([]::o::k::c::t::n::h::s::[]::[]::[]::[]::[]::[]::r) (lenz)
  have h5 := fetchAt (i:=2) (j:=14) (F:=fun U V => g::i::U::[]::[]::[]::o::k::c::t::n::h::s::[]::V::[]::[]::[]::[]::r)
    ⟨fun V => ⟨[g,i],[]::[]::[]::o::k::c::t::n::h::s::[]::V::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i,U,[],[],[],o,k,c,t,n,h,s,[]],[]::[]::[]::[]::r,rfl,fun _ => rfl⟩⟩ (z) ([]) (lenz)
  have h6 := saveAt (i:=7) (j:=2) (F:=fun U V => g::i::V::[]::[]::[]::o::U::c::t::n::h::s::[]::z::[]::[]::[]::[]::r)
    ⟨fun V => ⟨[g,i,V,[],[],[],o],c::t::n::h::s::[]::z::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i],[]::[]::[]::o::U::c::t::n::h::s::[]::z::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩⟩ (k) ([]) (lenk)
  have h7 := clearAt [g,i,packetWord (k) ([]),[],[],[],o] (k) (c::t::n::h::s::[]::z::[]::[]::[]::[]::r) (lenk)
  have h8 := fetchAt (i:=2) (j:=15) (F:=fun U V => g::i::U::[]::[]::[]::o::[]::c::t::n::h::s::[]::z::V::[]::[]::[]::r)
    ⟨fun V => ⟨[g,i],[]::[]::[]::o::[]::c::t::n::h::s::[]::z::V::[]::[]::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i,U,[],[],[],o,[],c,t,n,h,s,[],z],[]::[]::[]::r,rfl,fun _ => rfl⟩⟩ (k) ([]) (lenk)
  have h9 := saveAt (i:=9) (j:=2) (F:=fun U V => g::i::V::[]::[]::[]::o::[]::c::U::n::h::s::[]::z::k::[]::[]::[]::r)
    ⟨fun V => ⟨[g,i,V,[],[],[],o,[],c],n::h::s::[]::z::k::[]::[]::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i],[]::[]::[]::o::[]::c::U::n::h::s::[]::z::k::[]::[]::[]::r,rfl,fun _ => rfl⟩⟩ (t) ([]) (lent)
  have h10 := clearAt [g,i,packetWord (t) ([]),[],[],[],o,[],c] (t) (n::h::s::[]::z::k::[]::[]::[]::r) (lent)
  have h11 := fetchAt (i:=2) (j:=16) (F:=fun U V => g::i::U::[]::[]::[]::o::[]::c::[]::n::h::s::[]::z::k::V::[]::[]::r)
    ⟨fun V => ⟨[g,i],[]::[]::[]::o::[]::c::[]::n::h::s::[]::z::k::V::[]::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i,U,[],[],[],o,[],c,[],n,h,s,[],z,k],[]::[]::r,rfl,fun _ => rfl⟩⟩ (t) ([]) (lent)
  have h12 := saveAt (i:=10) (j:=2) (F:=fun U V => g::i::V::[]::[]::[]::o::[]::c::[]::U::h::s::[]::z::k::t::[]::[]::r)
    ⟨fun V => ⟨[g,i,V,[],[],[],o,[],c,[]],h::s::[]::z::k::t::[]::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i],[]::[]::[]::o::[]::c::[]::U::h::s::[]::z::k::t::[]::[]::r,rfl,fun _ => rfl⟩⟩ (n) ([]) (lenn)
  have h13 := clearAt [g,i,packetWord (n) ([]),[],[],[],o,[],c,[]] (n) (h::s::[]::z::k::t::[]::[]::r) (lenn)
  have h14 := fetchAt (i:=2) (j:=17) (F:=fun U V => g::i::U::[]::[]::[]::o::[]::c::[]::[]::h::s::[]::z::k::t::V::[]::r)
    ⟨fun V => ⟨[g,i],[]::[]::[]::o::[]::c::[]::[]::h::s::[]::z::k::t::V::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i,U,[],[],[],o,[],c,[],[],h,s,[],z,k,t],[]::r,rfl,fun _ => rfl⟩⟩ (n) ([]) (lenn)
  have h15 := saveAt (i:=12) (j:=2) (F:=fun U V => g::i::V::[]::[]::[]::o::[]::c::[]::[]::h::U::[]::z::k::t::n::[]::r)
    ⟨fun V => ⟨[g,i,V,[],[],[],o,[],c,[],[],h],[]::z::k::t::n::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i],[]::[]::[]::o::[]::c::[]::[]::h::U::[]::z::k::t::n::[]::r,rfl,fun _ => rfl⟩⟩ (s) ([]) (lens)
  have h16 := clearAt [g,i,packetWord (s) ([]),[],[],[],o,[],c,[],[],h] (s) ([]::z::k::t::n::[]::r) (lens)
  have h17 := fetchAt (i:=2) (j:=13) (F:=fun U V => g::i::U::[]::[]::[]::o::[]::c::[]::[]::h::[]::V::z::k::t::n::[]::r)
    ⟨fun V => ⟨[g,i],[]::[]::[]::o::[]::c::[]::[]::h::[]::V::z::k::t::n::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i,U,[],[],[],o,[],c,[],[],h,[]],z::k::t::n::[]::r,rfl,fun _ => rfl⟩⟩ (s) ([]) (lens)
  have h18 := saveAt (i:=11) (j:=2) (F:=fun U V => g::i::V::[]::[]::[]::o::[]::c::[]::[]::U::[]::s::z::k::t::n::[]::r)
    ⟨fun V => ⟨[g,i,V,[],[],[],o,[],c,[],[]],[]::s::z::k::t::n::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i],[]::[]::[]::o::[]::c::[]::[]::U::[]::s::z::k::t::n::[]::r,rfl,fun _ => rfl⟩⟩ (h) ([]) (lenh)
  have h19 := clearAt [g,i,packetWord (h) ([]),[],[],[],o,[],c,[],[]] (h) ([]::s::z::k::t::n::[]::r) (lenh)
  have h20 := fetchAt (i:=2) (j:=12) (F:=fun U V => g::i::U::[]::[]::[]::o::[]::c::[]::[]::[]::V::s::z::k::t::n::[]::r)
    ⟨fun V => ⟨[g,i],[]::[]::[]::o::[]::c::[]::[]::[]::V::s::z::k::t::n::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i,U,[],[],[],o,[],c,[],[],[]],s::z::k::t::n::[]::r,rfl,fun _ => rfl⟩⟩ (h) ([]) (lenh)
  have h21 := clearAt [g,i,[],[],[],[],o,[]] (c) ([]::[]::[]::h::s::z::k::t::n::[]::r) (lenc)
  have h22 := write d [g,i,[],[]] ([]) ([]::o::[]::[]::[]::[]::[]::h::s::z::k::t::n::[]::r) false
  exact h0.next (h1.next (h2.next (h3.next (h4.next (h5.next (h6.next (h7.next (h8.next (h9.next (h10.next (h11.next (h12.next (h13.next (h14.next (h15.next (h16.next (h17.next (h18.next (h19.next (h20.next (h21.next (h22))))))))))))))))))))))
#print axioms BaseOk
end SatReview.Gen.Hist.VM.Cascade

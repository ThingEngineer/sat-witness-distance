import DuplexCollect
namespace SatReview.Gen.Hist.VM.Duplex
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def ResetCode := spill 14 2 ;; wipe 14 ;; fetch 2 7 ;; spill 15 2 ;; wipe 15 ;; fetch 2 8 ;; spill 16 2 ;; wipe 16 ;; fetch 2 9 ;; spill 17 2 ;; wipe 17 ;; fetch 2 10
def Reset : Flow.Piece := ⟨ResetCode.code,Forge.price ResetCode⟩
def ResetInput (g i z y u k c t n o : Bits) (r : Bank) :=
  g::i::[]::[]::z::[]::[]::[]::[]::[]::[]::y::u::[]::k::c::t::n::o::r
theorem ResetOk (g i z y u k c t n o : Bits) (r : Bank) :
    Executes Reset (ResetInput g i z y u k c t n o r)
      (g::i::[]::[]::z::[]::[]::k::c::t::n::y::u::[]::[]::[]::[]::[]::o::r) := by
  let bank0 := ResetInput g i z y u k c t n o r
  let d := Flow.mass bank0
  have lenk : k.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenc : c.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lent : t.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenn : n.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  apply Flow.charge (p:=ResetCode)
  have h0 := saveAt (i:=14) (j:=2) (F:=fun U V => g::i::V::[]::z::[]::[]::[]::[]::[]::[]::y::u::[]::U::c::t::n::o::r)
    ⟨fun V => ⟨[g,i,V,[],z,[],[],[],[],[],[],y,u,[]],c::t::n::o::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i],[]::z::[]::[]::[]::[]::[]::[]::y::u::[]::U::c::t::n::o::r,rfl,fun _ => rfl⟩⟩ (k) ([]) (lenk)
  have h1 := clearAt [g,i,packetWord (k) ([]),[],z,[],[],[],[],[],[],y,u,[]] (k) (c::t::n::o::r) (lenk)
  have h2 := fetchAt (i:=2) (j:=7) (F:=fun U V => g::i::U::[]::z::[]::[]::V::[]::[]::[]::y::u::[]::[]::c::t::n::o::r)
    ⟨fun V => ⟨[g,i],[]::z::[]::[]::V::[]::[]::[]::y::u::[]::[]::c::t::n::o::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i,U,[],z,[],[]],[]::[]::[]::y::u::[]::[]::c::t::n::o::r,rfl,fun _ => rfl⟩⟩ (k) ([]) (lenk)
  have h3 := saveAt (i:=15) (j:=2) (F:=fun U V => g::i::V::[]::z::[]::[]::k::[]::[]::[]::y::u::[]::[]::U::t::n::o::r)
    ⟨fun V => ⟨[g,i,V,[],z,[],[],k,[],[],[],y,u,[],[]],t::n::o::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i],[]::z::[]::[]::k::[]::[]::[]::y::u::[]::[]::U::t::n::o::r,rfl,fun _ => rfl⟩⟩ (c) ([]) (lenc)
  have h4 := clearAt [g,i,packetWord (c) ([]),[],z,[],[],k,[],[],[],y,u,[],[]] (c) (t::n::o::r) (lenc)
  have h5 := fetchAt (i:=2) (j:=8) (F:=fun U V => g::i::U::[]::z::[]::[]::k::V::[]::[]::y::u::[]::[]::[]::t::n::o::r)
    ⟨fun V => ⟨[g,i],[]::z::[]::[]::k::V::[]::[]::y::u::[]::[]::[]::t::n::o::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i,U,[],z,[],[],k],[]::[]::y::u::[]::[]::[]::t::n::o::r,rfl,fun _ => rfl⟩⟩ (c) ([]) (lenc)
  have h6 := saveAt (i:=16) (j:=2) (F:=fun U V => g::i::V::[]::z::[]::[]::k::c::[]::[]::y::u::[]::[]::[]::U::n::o::r)
    ⟨fun V => ⟨[g,i,V,[],z,[],[],k,c,[],[],y,u,[],[],[]],n::o::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i],[]::z::[]::[]::k::c::[]::[]::y::u::[]::[]::[]::U::n::o::r,rfl,fun _ => rfl⟩⟩ (t) ([]) (lent)
  have h7 := clearAt [g,i,packetWord (t) ([]),[],z,[],[],k,c,[],[],y,u,[],[],[]] (t) (n::o::r) (lent)
  have h8 := fetchAt (i:=2) (j:=9) (F:=fun U V => g::i::U::[]::z::[]::[]::k::c::V::[]::y::u::[]::[]::[]::[]::n::o::r)
    ⟨fun V => ⟨[g,i],[]::z::[]::[]::k::c::V::[]::y::u::[]::[]::[]::[]::n::o::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i,U,[],z,[],[],k,c],[]::y::u::[]::[]::[]::[]::n::o::r,rfl,fun _ => rfl⟩⟩ (t) ([]) (lent)
  have h9 := saveAt (i:=17) (j:=2) (F:=fun U V => g::i::V::[]::z::[]::[]::k::c::t::[]::y::u::[]::[]::[]::[]::U::o::r)
    ⟨fun V => ⟨[g,i,V,[],z,[],[],k,c,t,[],y,u,[],[],[],[]],o::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i],[]::z::[]::[]::k::c::t::[]::y::u::[]::[]::[]::[]::U::o::r,rfl,fun _ => rfl⟩⟩ (n) ([]) (lenn)
  have h10 := clearAt [g,i,packetWord (n) ([]),[],z,[],[],k,c,t,[],y,u,[],[],[],[]] (n) (o::r) (lenn)
  have h11 := fetchAt (i:=2) (j:=10) (F:=fun U V => g::i::U::[]::z::[]::[]::k::c::t::V::y::u::[]::[]::[]::[]::[]::o::r)
    ⟨fun V => ⟨[g,i],[]::z::[]::[]::k::c::t::V::y::u::[]::[]::[]::[]::[]::o::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i,U,[],z,[],[],k,c,t],y::u::[]::[]::[]::[]::[]::o::r,rfl,fun _ => rfl⟩⟩ (n) ([]) (lenn)
  exact h0.next (h1.next (h2.next (h3.next (h4.next (h5.next (h6.next (h7.next (h8.next (h9.next (h10.next (h11)))))))))))
#print axioms ResetOk
end SatReview.Gen.Hist.VM.Duplex

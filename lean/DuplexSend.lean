import DuplexSave
namespace SatReview.Gen.Hist.VM.Duplex
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def SendCode := spill 9 2 ;; wipe 9 ;; fetch 2 16 ;; spill 10 2 ;; wipe 10 ;; fetch 2 17 ;; Start.twin 17 3 ;; Start.twin 16 10 ;; spill 4 2 ;; wipe 4 ;; fetch 2 9
def Send : Flow.Piece := ⟨SendCode.code,Forge.price SendCode⟩
def SendInput (g i x t n y u z k c : Bits) (r : Bank) :=
  g::i::[]::[]::x::[]::[]::[]::[]::t::n::y::u::z::k::c::[]::[]::[]::r
theorem SendOk (g i x t n y u z k c : Bits) (r : Bank) :
    Executes Send (SendInput g i x t n y u z k c r)
      (g::i::[]::n::[]::[]::[]::[]::[]::x::t::y::u::z::k::c::t::n::[]::r) := by
  let bank0 := SendInput g i x t n y u z k c r
  let d := Flow.mass bank0
  have lent : t.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenn : n.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenx : x.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  apply Flow.charge (p:=SendCode)
  have h0 := saveAt (i:=9) (j:=2) (F:=fun U V => g::i::V::[]::x::[]::[]::[]::[]::U::n::y::u::z::k::c::[]::[]::[]::r)
    ⟨fun V => ⟨[g,i,V,[],x,[],[],[],[]],n::y::u::z::k::c::[]::[]::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i],[]::x::[]::[]::[]::[]::U::n::y::u::z::k::c::[]::[]::[]::r,rfl,fun _ => rfl⟩⟩ (t) ([]) (lent)
  have h1 := clearAt [g,i,packetWord (t) ([]),[],x,[],[],[],[]] (t) (n::y::u::z::k::c::[]::[]::[]::r) (lent)
  have h2 := fetchAt (i:=2) (j:=16) (F:=fun U V => g::i::U::[]::x::[]::[]::[]::[]::[]::n::y::u::z::k::c::V::[]::[]::r)
    ⟨fun V => ⟨[g,i],[]::x::[]::[]::[]::[]::[]::n::y::u::z::k::c::V::[]::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i,U,[],x,[],[],[],[],[],n,y,u,z,k,c],[]::[]::r,rfl,fun _ => rfl⟩⟩ (t) ([]) (lent)
  have h3 := saveAt (i:=10) (j:=2) (F:=fun U V => g::i::V::[]::x::[]::[]::[]::[]::[]::U::y::u::z::k::c::t::[]::[]::r)
    ⟨fun V => ⟨[g,i,V,[],x,[],[],[],[],[]],y::u::z::k::c::t::[]::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i],[]::x::[]::[]::[]::[]::[]::U::y::u::z::k::c::t::[]::[]::r,rfl,fun _ => rfl⟩⟩ (n) ([]) (lenn)
  have h4 := clearAt [g,i,packetWord (n) ([]),[],x,[],[],[],[],[]] (n) (y::u::z::k::c::t::[]::[]::r) (lenn)
  have h5 := fetchAt (i:=2) (j:=17) (F:=fun U V => g::i::U::[]::x::[]::[]::[]::[]::[]::[]::y::u::z::k::c::t::V::[]::r)
    ⟨fun V => ⟨[g,i],[]::x::[]::[]::[]::[]::[]::[]::y::u::z::k::c::t::V::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i,U,[],x,[],[],[],[],[],[],y,u,z,k,c,t],[]::r,rfl,fun _ => rfl⟩⟩ (n) ([]) (lenn)
  have h6 := twinOk (i:=16) (j:=2) (F:=fun U V => i::[]::V::x::[]::[]::[]::[]::[]::[]::y::u::z::k::c::t::U::[]::r)
    ⟨fun V => ⟨[i,[],V,x,[],[],[],[],[],[],y,u,z,k,c,t],[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[i,[]],x::[]::[]::[]::[]::[]::[]::y::u::z::k::c::t::U::[]::r,rfl,fun _ => rfl⟩⟩
    (n) (g) (lenn)
  have h7 := twinOk (i:=15) (j:=9) (F:=fun U V => i::[]::n::x::[]::[]::[]::[]::[]::V::y::u::z::k::c::U::n::[]::r)
    ⟨fun V => ⟨[i,[],n,x,[],[],[],[],[],V,y,u,z,k,c],n::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[i,[],n,x,[],[],[],[],[]],y::u::z::k::c::U::n::[]::r,rfl,fun _ => rfl⟩⟩
    (t) (g) (lent)
  have h8 := saveAt (i:=4) (j:=2) (F:=fun U V => g::i::V::n::U::[]::[]::[]::[]::[]::t::y::u::z::k::c::t::n::[]::r)
    ⟨fun V => ⟨[g,i,V,n],[]::[]::[]::[]::[]::t::y::u::z::k::c::t::n::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i],n::U::[]::[]::[]::[]::[]::t::y::u::z::k::c::t::n::[]::r,rfl,fun _ => rfl⟩⟩ (x) ([]) (lenx)
  have h9 := clearAt [g,i,packetWord (x) ([]),n] (x) ([]::[]::[]::[]::[]::t::y::u::z::k::c::t::n::[]::r) (lenx)
  have h10 := fetchAt (i:=2) (j:=9) (F:=fun U V => g::i::U::n::[]::[]::[]::[]::[]::V::t::y::u::z::k::c::t::n::[]::r)
    ⟨fun V => ⟨[g,i],n::[]::[]::[]::[]::[]::V::t::y::u::z::k::c::t::n::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i,U,n,[],[],[],[],[]],t::y::u::z::k::c::t::n::[]::r,rfl,fun _ => rfl⟩⟩ (x) ([]) (lenx)
  exact h0.next (h1.next (h2.next (h3.next (h4.next (h5.next (h6.next (h7.next (h8.next (h9.next (h10))))))))))
#print axioms SendOk
end SatReview.Gen.Hist.VM.Duplex

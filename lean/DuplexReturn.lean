import DuplexMove
namespace SatReview.Gen.Hist.VM.Duplex
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def ReturnCode := spill 4 2 ;; wipe 4 ;; fetch 2 12 ;; spill 13 2 ;; wipe 13 ;; fetch 2 4 ;; spill 14 2 ;; wipe 14 ;; fetch 2 7
def Return : Flow.Piece := ⟨ReturnCode.code,Forge.price ReturnCode⟩
def ReturnInput (g i u c t n y x k : Bits) (r : Bank) :=
  g::i::[]::[]::u::[]::[]::[]::c::t::n::y::[]::x::k::[]::[]::[]::[]::[]::r
theorem ReturnOk (g i u c t n y x k : Bits) (r : Bank) :
    Executes Return (ReturnInput g i u c t n y x k r)
      (g::i::[]::[]::x::[]::[]::k::c::t::n::y::u::[]::[]::[]::[]::[]::[]::[]::r) := by
  let bank0 := ReturnInput g i u c t n y x k r
  let d := Flow.mass bank0
  have lenu : u.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenx : x.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenk : k.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  apply Flow.charge (p:=ReturnCode)
  have h0 := saveAt (i:=4) (j:=2) (F:=fun U V => g::i::V::[]::U::[]::[]::[]::c::t::n::y::[]::x::k::[]::[]::[]::[]::[]::r)
    ⟨fun V => ⟨[g,i,V,[]],[]::[]::[]::c::t::n::y::[]::x::k::[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i],[]::U::[]::[]::[]::c::t::n::y::[]::x::k::[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩⟩ (u) ([]) (lenu)
  have h1 := clearAt [g,i,packetWord (u) ([]),[]] (u) ([]::[]::[]::c::t::n::y::[]::x::k::[]::[]::[]::[]::[]::r) (lenu)
  have h2 := fetchAt (i:=2) (j:=12) (F:=fun U V => g::i::U::[]::[]::[]::[]::[]::c::t::n::y::V::x::k::[]::[]::[]::[]::[]::r)
    ⟨fun V => ⟨[g,i],[]::[]::[]::[]::[]::c::t::n::y::V::x::k::[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i,U,[],[],[],[],[],c,t,n,y],x::k::[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩⟩ (u) ([]) (lenu)
  have h3 := saveAt (i:=13) (j:=2) (F:=fun U V => g::i::V::[]::[]::[]::[]::[]::c::t::n::y::u::U::k::[]::[]::[]::[]::[]::r)
    ⟨fun V => ⟨[g,i,V,[],[],[],[],[],c,t,n,y,u],k::[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i],[]::[]::[]::[]::[]::c::t::n::y::u::U::k::[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩⟩ (x) ([]) (lenx)
  have h4 := clearAt [g,i,packetWord (x) ([]),[],[],[],[],[],c,t,n,y,u] (x) (k::[]::[]::[]::[]::[]::r) (lenx)
  have h5 := fetchAt (i:=2) (j:=4) (F:=fun U V => g::i::U::[]::V::[]::[]::[]::c::t::n::y::u::[]::k::[]::[]::[]::[]::[]::r)
    ⟨fun V => ⟨[g,i],[]::V::[]::[]::[]::c::t::n::y::u::[]::k::[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i,U,[]],[]::[]::[]::c::t::n::y::u::[]::k::[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩⟩ (x) ([]) (lenx)
  have h6 := saveAt (i:=14) (j:=2) (F:=fun U V => g::i::V::[]::x::[]::[]::[]::c::t::n::y::u::[]::U::[]::[]::[]::[]::[]::r)
    ⟨fun V => ⟨[g,i,V,[],x,[],[],[],c,t,n,y,u,[]],[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i],[]::x::[]::[]::[]::c::t::n::y::u::[]::U::[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩⟩ (k) ([]) (lenk)
  have h7 := clearAt [g,i,packetWord (k) ([]),[],x,[],[],[],c,t,n,y,u,[]] (k) ([]::[]::[]::[]::[]::r) (lenk)
  have h8 := fetchAt (i:=2) (j:=7) (F:=fun U V => g::i::U::[]::x::[]::[]::V::c::t::n::y::u::[]::[]::[]::[]::[]::[]::[]::r)
    ⟨fun V => ⟨[g,i],[]::x::[]::[]::V::c::t::n::y::u::[]::[]::[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i,U,[],x,[],[]],c::t::n::y::u::[]::[]::[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩⟩ (k) ([]) (lenk)
  exact h0.next (h1.next (h2.next (h3.next (h4.next (h5.next (h6.next (h7.next (h8))))))))
#print axioms ReturnOk
end SatReview.Gen.Hist.VM.Duplex

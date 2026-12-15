import DuplexSend
namespace SatReview.Gen.Hist.VM.Duplex
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def CollectCode := spill 8 2 ;; wipe 8 ;; fetch 2 18 ;; wipe 9 ;; spill 13 2 ;; wipe 13 ;; fetch 2 4
def Collect : Flow.Piece := ⟨CollectCode.code,Forge.price CollectCode⟩
def CollectInput (g i o x y u z k c t n : Bits) (r : Bank) :=
  g::i::[]::[]::[]::[]::[]::[]::o::x::[]::y::u::z::k::c::t::n::[]::r
theorem CollectOk (g i o x y u z k c t n : Bits) (r : Bank) :
    Executes Collect (CollectInput g i o x y u z k c t n r)
      (g::i::[]::[]::z::[]::[]::[]::[]::[]::[]::y::u::[]::k::c::t::n::o::r) := by
  let bank0 := CollectInput g i o x y u z k c t n r
  let d := Flow.mass bank0
  have leno : o.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenx : x.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenz : z.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  apply Flow.charge (p:=CollectCode)
  have h0 := saveAt (i:=8) (j:=2) (F:=fun U V => g::i::V::[]::[]::[]::[]::[]::U::x::[]::y::u::z::k::c::t::n::[]::r)
    ⟨fun V => ⟨[g,i,V,[],[],[],[],[]],x::[]::y::u::z::k::c::t::n::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i],[]::[]::[]::[]::[]::U::x::[]::y::u::z::k::c::t::n::[]::r,rfl,fun _ => rfl⟩⟩ (o) ([]) (leno)
  have h1 := clearAt [g,i,packetWord (o) ([]),[],[],[],[],[]] (o) (x::[]::y::u::z::k::c::t::n::[]::r) (leno)
  have h2 := fetchAt (i:=2) (j:=18) (F:=fun U V => g::i::U::[]::[]::[]::[]::[]::[]::x::[]::y::u::z::k::c::t::n::V::r)
    ⟨fun V => ⟨[g,i],[]::[]::[]::[]::[]::[]::x::[]::y::u::z::k::c::t::n::V::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i,U,[],[],[],[],[],[],x,[],y,u,z,k,c,t,n],r,rfl,fun _ => rfl⟩⟩ (o) ([]) (leno)
  have h3 := clearAt [g,i,[],[],[],[],[],[],[]] (x) ([]::y::u::z::k::c::t::n::o::r) (lenx)
  have h4 := saveAt (i:=13) (j:=2) (F:=fun U V => g::i::V::[]::[]::[]::[]::[]::[]::[]::[]::y::u::U::k::c::t::n::o::r)
    ⟨fun V => ⟨[g,i,V,[],[],[],[],[],[],[],[],y,u],k::c::t::n::o::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i],[]::[]::[]::[]::[]::[]::[]::[]::y::u::U::k::c::t::n::o::r,rfl,fun _ => rfl⟩⟩ (z) ([]) (lenz)
  have h5 := clearAt [g,i,packetWord (z) ([]),[],[],[],[],[],[],[],[],y,u] (z) (k::c::t::n::o::r) (lenz)
  have h6 := fetchAt (i:=2) (j:=4) (F:=fun U V => g::i::U::[]::V::[]::[]::[]::[]::[]::[]::y::u::[]::k::c::t::n::o::r)
    ⟨fun V => ⟨[g,i],[]::V::[]::[]::[]::[]::[]::[]::y::u::[]::k::c::t::n::o::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i,U,[]],[]::[]::[]::[]::[]::[]::y::u::[]::k::c::t::n::o::r,rfl,fun _ => rfl⟩⟩ (z) ([]) (lenz)
  exact h0.next (h1.next (h2.next (h3.next (h4.next (h5.next (h6))))))
#print axioms CollectOk
end SatReview.Gen.Hist.VM.Duplex

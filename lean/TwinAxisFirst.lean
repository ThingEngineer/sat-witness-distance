import CascadeMachine
namespace SatReview.Gen.Hist.VM.TwinAxis
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def FirstCode := wipe 7 ;; wipe 8 ;; spill 6 2 ;; wipe 6 ;; fetch 2 19 ;; spill 11 2 ;; wipe 11 ;; fetch 2 7 ;; spill 12 2 ;; wipe 12 ;; fetch 2 8 ;; Start.twin 8 20 ;; put 11 false
def First : Flow.Piece := ⟨FirstCode.code,Forge.price FirstCode⟩
def FirstInput (g i x y k c t d w n : Bits) (r : Bank) :=
  g::i::[]::[]::x::[]::y::k::c::t::d::w::n::[]::[]::[]::[]::[]::[]::[]::[]::r
theorem FirstOk (g i x y k c t d w n : Bits) (r : Bank) :
    Executes First (FirstInput g i x y k c t d w n r)
      (g::i::[]::[]::x::[]::[]::w::n::t::d::(false::[])::[]::[]::[]::[]::[]::[]::[]::y::n::r) := by
  let bank0 := FirstInput g i x y k c t d w n r
  let size0 := Flow.mass bank0
  have lenk : k.length ≤ size0 := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenc : c.length ≤ size0 := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have leny : y.length ≤ size0 := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenw : w.length ≤ size0 := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenn : n.length ≤ size0 := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  apply Flow.charge (p:=FirstCode)
  have h0 := clearAt [g,i,[],[],x,[],y] (k) (c::t::d::w::n::[]::[]::[]::[]::[]::[]::[]::[]::r) (lenk)
  have h1 := clearAt [g,i,[],[],x,[],y,[]] (c) (t::d::w::n::[]::[]::[]::[]::[]::[]::[]::[]::r) (lenc)
  have h2 := saveAt (i:=6) (j:=2) (F:=fun U V => g::i::V::[]::x::[]::U::[]::[]::t::d::w::n::[]::[]::[]::[]::[]::[]::[]::[]::r)
    ⟨fun V => ⟨[g,i,V,[],x,[]],[]::[]::t::d::w::n::[]::[]::[]::[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i],[]::x::[]::U::[]::[]::t::d::w::n::[]::[]::[]::[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩⟩ (y) ([]) (leny)
  have h3 := clearAt [g,i,packetWord (y) ([]),[],x,[]] (y) ([]::[]::t::d::w::n::[]::[]::[]::[]::[]::[]::[]::[]::r) (leny)
  have h4 := fetchAt (i:=2) (j:=19) (F:=fun U V => g::i::U::[]::x::[]::[]::[]::[]::t::d::w::n::[]::[]::[]::[]::[]::[]::V::[]::r)
    ⟨fun V => ⟨[g,i],[]::x::[]::[]::[]::[]::t::d::w::n::[]::[]::[]::[]::[]::[]::V::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i,U,[],x,[],[],[],[],t,d,w,n,[],[],[],[],[],[]],[]::r,rfl,fun _ => rfl⟩⟩ (y) ([]) (leny)
  have h5 := saveAt (i:=11) (j:=2) (F:=fun U V => g::i::V::[]::x::[]::[]::[]::[]::t::d::U::n::[]::[]::[]::[]::[]::[]::y::[]::r)
    ⟨fun V => ⟨[g,i,V,[],x,[],[],[],[],t,d],n::[]::[]::[]::[]::[]::[]::y::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i],[]::x::[]::[]::[]::[]::t::d::U::n::[]::[]::[]::[]::[]::[]::y::[]::r,rfl,fun _ => rfl⟩⟩ (w) ([]) (lenw)
  have h6 := clearAt [g,i,packetWord (w) ([]),[],x,[],[],[],[],t,d] (w) (n::[]::[]::[]::[]::[]::[]::y::[]::r) (lenw)
  have h7 := fetchAt (i:=2) (j:=7) (F:=fun U V => g::i::U::[]::x::[]::[]::V::[]::t::d::[]::n::[]::[]::[]::[]::[]::[]::y::[]::r)
    ⟨fun V => ⟨[g,i],[]::x::[]::[]::V::[]::t::d::[]::n::[]::[]::[]::[]::[]::[]::y::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i,U,[],x,[],[]],[]::t::d::[]::n::[]::[]::[]::[]::[]::[]::y::[]::r,rfl,fun _ => rfl⟩⟩ (w) ([]) (lenw)
  have h8 := saveAt (i:=12) (j:=2) (F:=fun U V => g::i::V::[]::x::[]::[]::w::[]::t::d::[]::U::[]::[]::[]::[]::[]::[]::y::[]::r)
    ⟨fun V => ⟨[g,i,V,[],x,[],[],w,[],t,d,[]],[]::[]::[]::[]::[]::[]::y::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i],[]::x::[]::[]::w::[]::t::d::[]::U::[]::[]::[]::[]::[]::[]::y::[]::r,rfl,fun _ => rfl⟩⟩ (n) ([]) (lenn)
  have h9 := clearAt [g,i,packetWord (n) ([]),[],x,[],[],w,[],t,d,[]] (n) ([]::[]::[]::[]::[]::[]::y::[]::r) (lenn)
  have h10 := fetchAt (i:=2) (j:=8) (F:=fun U V => g::i::U::[]::x::[]::[]::w::V::t::d::[]::[]::[]::[]::[]::[]::[]::[]::y::[]::r)
    ⟨fun V => ⟨[g,i],[]::x::[]::[]::w::V::t::d::[]::[]::[]::[]::[]::[]::[]::[]::y::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i,U,[],x,[],[],w],t::d::[]::[]::[]::[]::[]::[]::[]::[]::y::[]::r,rfl,fun _ => rfl⟩⟩ (n) ([]) (lenn)
  have h11 := twinOk (i:=7) (j:=19) (F:=fun U V => i::[]::[]::x::[]::[]::w::U::t::d::[]::[]::[]::[]::[]::[]::[]::[]::y::V::r)
    ⟨fun V => ⟨[i,[],[],x,[],[],w],t::d::[]::[]::[]::[]::[]::[]::[]::[]::y::V::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[i,[],[],x,[],[],w,U,t,d,[],[],[],[],[],[],[],[],y],r,rfl,fun _ => rfl⟩⟩
    (n) (g) (lenn)
  have h12 := write size0 [g,i,[],[],x,[],[],w,n,t,d] ([]) ([]::[]::[]::[]::[]::[]::[]::y::n::r) false
  exact h0.next (h1.next (h2.next (h3.next (h4.next (h5.next (h6.next (h7.next (h8.next (h9.next (h10.next (h11.next (h12))))))))))))
#print axioms FirstOk
end SatReview.Gen.Hist.VM.TwinAxis

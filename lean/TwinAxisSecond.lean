import TwinAxisFirst
namespace SatReview.Gen.Hist.VM.TwinAxis
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def SecondCode := wipe 14 ;; spill 15 2 ;; wipe 15 ;; fetch 2 7 ;; spill 16 2 ;; wipe 16 ;; fetch 2 9 ;; spill 17 2 ;; wipe 17 ;; fetch 2 10 ;; spill 4 2 ;; wipe 4 ;; fetch 2 11 ;; spill 19 2 ;; wipe 19 ;; fetch 2 4 ;; spill 20 2 ;; wipe 20 ;; fetch 2 8 ;; spill 6 2 ;; wipe 6 ;; fetch 2 19
def Second : Flow.Piece := ⟨SecondCode.code,Forge.price SecondCode⟩
def SecondInput (g i f o z w t d y n : Bits) (r : Bank) :=
  g::i::[]::[]::f::[]::o::[]::[]::[]::[]::[]::[]::[]::z::w::t::d::[]::y::n::r
theorem SecondOk (g i f o z w t d y n : Bits) (r : Bank) :
    Executes Second (SecondInput g i f o z w t d y n r)
      (g::i::[]::[]::y::[]::[]::w::n::t::d::f::[]::[]::[]::[]::[]::[]::[]::o::[]::r) := by
  let bank0 := SecondInput g i f o z w t d y n r
  let size0 := Flow.mass bank0
  have lenz : z.length ≤ size0 := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenw : w.length ≤ size0 := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lent : t.length ≤ size0 := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lend : d.length ≤ size0 := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenf : f.length ≤ size0 := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have leny : y.length ≤ size0 := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenn : n.length ≤ size0 := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have leno : o.length ≤ size0 := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  apply Flow.charge (p:=SecondCode)
  have h0 := clearAt [g,i,[],[],f,[],o,[],[],[],[],[],[],[]] (z) (w::t::d::[]::y::n::r) (lenz)
  have h1 := saveAt (i:=15) (j:=2) (F:=fun U V => g::i::V::[]::f::[]::o::[]::[]::[]::[]::[]::[]::[]::[]::U::t::d::[]::y::n::r)
    ⟨fun V => ⟨[g,i,V,[],f,[],o,[],[],[],[],[],[],[],[]],t::d::[]::y::n::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i],[]::f::[]::o::[]::[]::[]::[]::[]::[]::[]::[]::U::t::d::[]::y::n::r,rfl,fun _ => rfl⟩⟩ (w) ([]) (lenw)
  have h2 := clearAt [g,i,packetWord (w) ([]),[],f,[],o,[],[],[],[],[],[],[],[]] (w) (t::d::[]::y::n::r) (lenw)
  have h3 := fetchAt (i:=2) (j:=7) (F:=fun U V => g::i::U::[]::f::[]::o::V::[]::[]::[]::[]::[]::[]::[]::[]::t::d::[]::y::n::r)
    ⟨fun V => ⟨[g,i],[]::f::[]::o::V::[]::[]::[]::[]::[]::[]::[]::[]::t::d::[]::y::n::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i,U,[],f,[],o],[]::[]::[]::[]::[]::[]::[]::[]::t::d::[]::y::n::r,rfl,fun _ => rfl⟩⟩ (w) ([]) (lenw)
  have h4 := saveAt (i:=16) (j:=2) (F:=fun U V => g::i::V::[]::f::[]::o::w::[]::[]::[]::[]::[]::[]::[]::[]::U::d::[]::y::n::r)
    ⟨fun V => ⟨[g,i,V,[],f,[],o,w,[],[],[],[],[],[],[],[]],d::[]::y::n::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i],[]::f::[]::o::w::[]::[]::[]::[]::[]::[]::[]::[]::U::d::[]::y::n::r,rfl,fun _ => rfl⟩⟩ (t) ([]) (lent)
  have h5 := clearAt [g,i,packetWord (t) ([]),[],f,[],o,w,[],[],[],[],[],[],[],[]] (t) (d::[]::y::n::r) (lent)
  have h6 := fetchAt (i:=2) (j:=9) (F:=fun U V => g::i::U::[]::f::[]::o::w::[]::V::[]::[]::[]::[]::[]::[]::[]::d::[]::y::n::r)
    ⟨fun V => ⟨[g,i],[]::f::[]::o::w::[]::V::[]::[]::[]::[]::[]::[]::[]::d::[]::y::n::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i,U,[],f,[],o,w,[]],[]::[]::[]::[]::[]::[]::[]::d::[]::y::n::r,rfl,fun _ => rfl⟩⟩ (t) ([]) (lent)
  have h7 := saveAt (i:=17) (j:=2) (F:=fun U V => g::i::V::[]::f::[]::o::w::[]::t::[]::[]::[]::[]::[]::[]::[]::U::[]::y::n::r)
    ⟨fun V => ⟨[g,i,V,[],f,[],o,w,[],t,[],[],[],[],[],[],[]],[]::y::n::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i],[]::f::[]::o::w::[]::t::[]::[]::[]::[]::[]::[]::[]::U::[]::y::n::r,rfl,fun _ => rfl⟩⟩ (d) ([]) (lend)
  have h8 := clearAt [g,i,packetWord (d) ([]),[],f,[],o,w,[],t,[],[],[],[],[],[],[]] (d) ([]::y::n::r) (lend)
  have h9 := fetchAt (i:=2) (j:=10) (F:=fun U V => g::i::U::[]::f::[]::o::w::[]::t::V::[]::[]::[]::[]::[]::[]::[]::[]::y::n::r)
    ⟨fun V => ⟨[g,i],[]::f::[]::o::w::[]::t::V::[]::[]::[]::[]::[]::[]::[]::[]::y::n::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i,U,[],f,[],o,w,[],t],[]::[]::[]::[]::[]::[]::[]::[]::y::n::r,rfl,fun _ => rfl⟩⟩ (d) ([]) (lend)
  have h10 := saveAt (i:=4) (j:=2) (F:=fun U V => g::i::V::[]::U::[]::o::w::[]::t::d::[]::[]::[]::[]::[]::[]::[]::[]::y::n::r)
    ⟨fun V => ⟨[g,i,V,[]],[]::o::w::[]::t::d::[]::[]::[]::[]::[]::[]::[]::[]::y::n::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i],[]::U::[]::o::w::[]::t::d::[]::[]::[]::[]::[]::[]::[]::[]::y::n::r,rfl,fun _ => rfl⟩⟩ (f) ([]) (lenf)
  have h11 := clearAt [g,i,packetWord (f) ([]),[]] (f) ([]::o::w::[]::t::d::[]::[]::[]::[]::[]::[]::[]::[]::y::n::r) (lenf)
  have h12 := fetchAt (i:=2) (j:=11) (F:=fun U V => g::i::U::[]::[]::[]::o::w::[]::t::d::V::[]::[]::[]::[]::[]::[]::[]::y::n::r)
    ⟨fun V => ⟨[g,i],[]::[]::[]::o::w::[]::t::d::V::[]::[]::[]::[]::[]::[]::[]::y::n::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i,U,[],[],[],o,w,[],t,d],[]::[]::[]::[]::[]::[]::[]::y::n::r,rfl,fun _ => rfl⟩⟩ (f) ([]) (lenf)
  have h13 := saveAt (i:=19) (j:=2) (F:=fun U V => g::i::V::[]::[]::[]::o::w::[]::t::d::f::[]::[]::[]::[]::[]::[]::[]::U::n::r)
    ⟨fun V => ⟨[g,i,V,[],[],[],o,w,[],t,d,f,[],[],[],[],[],[],[]],n::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i],[]::[]::[]::o::w::[]::t::d::f::[]::[]::[]::[]::[]::[]::[]::U::n::r,rfl,fun _ => rfl⟩⟩ (y) ([]) (leny)
  have h14 := clearAt [g,i,packetWord (y) ([]),[],[],[],o,w,[],t,d,f,[],[],[],[],[],[],[]] (y) (n::r) (leny)
  have h15 := fetchAt (i:=2) (j:=4) (F:=fun U V => g::i::U::[]::V::[]::o::w::[]::t::d::f::[]::[]::[]::[]::[]::[]::[]::[]::n::r)
    ⟨fun V => ⟨[g,i],[]::V::[]::o::w::[]::t::d::f::[]::[]::[]::[]::[]::[]::[]::[]::n::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i,U,[]],[]::o::w::[]::t::d::f::[]::[]::[]::[]::[]::[]::[]::[]::n::r,rfl,fun _ => rfl⟩⟩ (y) ([]) (leny)
  have h16 := saveAt (i:=20) (j:=2) (F:=fun U V => g::i::V::[]::y::[]::o::w::[]::t::d::f::[]::[]::[]::[]::[]::[]::[]::[]::U::r)
    ⟨fun V => ⟨[g,i,V,[],y,[],o,w,[],t,d,f,[],[],[],[],[],[],[],[]],r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i],[]::y::[]::o::w::[]::t::d::f::[]::[]::[]::[]::[]::[]::[]::[]::U::r,rfl,fun _ => rfl⟩⟩ (n) ([]) (lenn)
  have h17 := clearAt [g,i,packetWord (n) ([]),[],y,[],o,w,[],t,d,f,[],[],[],[],[],[],[],[]] (n) (r) (lenn)
  have h18 := fetchAt (i:=2) (j:=8) (F:=fun U V => g::i::U::[]::y::[]::o::w::V::t::d::f::[]::[]::[]::[]::[]::[]::[]::[]::[]::r)
    ⟨fun V => ⟨[g,i],[]::y::[]::o::w::V::t::d::f::[]::[]::[]::[]::[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i,U,[],y,[],o,w],t::d::f::[]::[]::[]::[]::[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩⟩ (n) ([]) (lenn)
  have h19 := saveAt (i:=6) (j:=2) (F:=fun U V => g::i::V::[]::y::[]::U::w::n::t::d::f::[]::[]::[]::[]::[]::[]::[]::[]::[]::r)
    ⟨fun V => ⟨[g,i,V,[],y,[]],w::n::t::d::f::[]::[]::[]::[]::[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i],[]::y::[]::U::w::n::t::d::f::[]::[]::[]::[]::[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩⟩ (o) ([]) (leno)
  have h20 := clearAt [g,i,packetWord (o) ([]),[],y,[]] (o) (w::n::t::d::f::[]::[]::[]::[]::[]::[]::[]::[]::[]::r) (leno)
  have h21 := fetchAt (i:=2) (j:=19) (F:=fun U V => g::i::U::[]::y::[]::[]::w::n::t::d::f::[]::[]::[]::[]::[]::[]::[]::V::[]::r)
    ⟨fun V => ⟨[g,i],[]::y::[]::[]::w::n::t::d::f::[]::[]::[]::[]::[]::[]::[]::V::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i,U,[],y,[],[],w,n,t,d,f,[],[],[],[],[],[],[]],[]::r,rfl,fun _ => rfl⟩⟩ (o) ([]) (leno)
  exact h0.next (h1.next (h2.next (h3.next (h4.next (h5.next (h6.next (h7.next (h8.next (h9.next (h10.next (h11.next (h12.next (h13.next (h14.next (h15.next (h16.next (h17.next (h18.next (h19.next (h20.next (h21)))))))))))))))))))))
#print axioms SecondOk
end SatReview.Gen.Hist.VM.TwinAxis

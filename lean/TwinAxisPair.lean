import TwinAxisSecond
namespace SatReview.Gen.Hist.VM.TwinAxis
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def PairCode := spill 19 2 ;; wipe 19 ;; fetch 2 5 ;; wipe 14 ;; wipe 15 ;; wipe 16 ;; wipe 17
def Pair : Flow.Piece := ⟨PairCode.code,Forge.price PairCode⟩
def PairInput (g i f o z w t d x : Bits) (r : Bank) :=
  g::i::[]::[]::f::[]::o::[]::[]::[]::[]::[]::[]::[]::z::w::t::d::[]::x::[]::r
theorem PairOk (g i f o z w t d x : Bits) (r : Bank) :
    Executes Pair (PairInput g i f o z w t d x r)
      (g::i::[]::[]::f::x::o::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r) := by
  let bank0 := PairInput g i f o z w t d x r
  let size0 := Flow.mass bank0
  have lenx : x.length ≤ size0 := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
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
  apply Flow.charge (p:=PairCode)
  have h0 := saveAt (i:=19) (j:=2) (F:=fun U V => g::i::V::[]::f::[]::o::[]::[]::[]::[]::[]::[]::[]::z::w::t::d::[]::U::[]::r)
    ⟨fun V => ⟨[g,i,V,[],f,[],o,[],[],[],[],[],[],[],z,w,t,d,[]],[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i],[]::f::[]::o::[]::[]::[]::[]::[]::[]::[]::z::w::t::d::[]::U::[]::r,rfl,fun _ => rfl⟩⟩ (x) ([]) (lenx)
  have h1 := clearAt [g,i,packetWord (x) ([]),[],f,[],o,[],[],[],[],[],[],[],z,w,t,d,[]] (x) ([]::r) (lenx)
  have h2 := fetchAt (i:=2) (j:=5) (F:=fun U V => g::i::U::[]::f::V::o::[]::[]::[]::[]::[]::[]::[]::z::w::t::d::[]::[]::[]::r)
    ⟨fun V => ⟨[g,i],[]::f::V::o::[]::[]::[]::[]::[]::[]::[]::z::w::t::d::[]::[]::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i,U,[],f],o::[]::[]::[]::[]::[]::[]::[]::z::w::t::d::[]::[]::[]::r,rfl,fun _ => rfl⟩⟩ (x) ([]) (lenx)
  have h3 := clearAt [g,i,[],[],f,x,o,[],[],[],[],[],[],[]] (z) (w::t::d::[]::[]::[]::r) (lenz)
  have h4 := clearAt [g,i,[],[],f,x,o,[],[],[],[],[],[],[],[]] (w) (t::d::[]::[]::[]::r) (lenw)
  have h5 := clearAt [g,i,[],[],f,x,o,[],[],[],[],[],[],[],[],[]] (t) (d::[]::[]::[]::r) (lent)
  have h6 := clearAt [g,i,[],[],f,x,o,[],[],[],[],[],[],[],[],[],[]] (d) ([]::[]::[]::r) (lend)
  exact h0.next (h1.next (h2.next (h3.next (h4.next (h5.next (h6))))))
#print axioms PairOk
end SatReview.Gen.Hist.VM.TwinAxis

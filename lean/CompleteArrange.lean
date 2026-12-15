import PanelsFinal
namespace SatReview.Gen.Hist.VM.Complete
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def ArrangeCode := wipe 1 ;; wipe 4 ;; wipe 7 ;; wipe 9 ;; wipe 10 ;; wipe 11 ;; spill 0 3 ;; wipe 0 ;; fetch 3 4 ;; spill 12 3 ;; wipe 12 ;; fetch 3 2
def Arrange : Flow.Piece := ⟨ArrangeCode.code,Forge.price ArrangeCode⟩
def ArrangeInput (g i z w t n y u : Bits) (r : Bank) :=
  g::i::[]::[]::z::[]::[]::w::[]::t::n::y::u::[]::r
theorem ArrangeOk (g i z w t n y u : Bits) (r : Bank) :
    Executes Arrange (ArrangeInput g i z w t n y u r)
      ([]::[]::u::[]::g::[]::[]::[]::[]::[]::[]::[]::[]::[]::r) := by
  let bank0 := ArrangeInput g i z w t n y u r
  let d := Flow.mass bank0
  have leni : i.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenz : z.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenw : w.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lent : t.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenn : n.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have leny : y.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have leng : g.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenu : u.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  apply Flow.charge (p:=ArrangeCode)
  have h0 := clearAt [g] (i) ([]::[]::z::[]::[]::w::[]::t::n::y::u::[]::r) (leni)
  have h1 := clearAt [g,[],[],[]] (z) ([]::[]::w::[]::t::n::y::u::[]::r) (lenz)
  have h2 := clearAt [g,[],[],[],[],[],[]] (w) ([]::t::n::y::u::[]::r) (lenw)
  have h3 := clearAt [g,[],[],[],[],[],[],[],[]] (t) (n::y::u::[]::r) (lent)
  have h4 := clearAt [g,[],[],[],[],[],[],[],[],[]] (n) (y::u::[]::r) (lenn)
  have h5 := clearAt [g,[],[],[],[],[],[],[],[],[],[]] (y) (u::[]::r) (leny)
  have h6 := saveAt (i:=0) (j:=3) (F:=fun U V => U::[]::[]::V::[]::[]::[]::[]::[]::[]::[]::[]::u::[]::r)
    ⟨fun V => ⟨[],[]::[]::V::[]::[]::[]::[]::[]::[]::[]::[]::u::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[U,[],[]],[]::[]::[]::[]::[]::[]::[]::[]::u::[]::r,rfl,fun _ => rfl⟩⟩ (g) ([]) (leng)
  have h7 := clearAt [] (g) ([]::[]::packetWord (g) ([])::[]::[]::[]::[]::[]::[]::[]::[]::u::[]::r) (leng)
  have h8 := fetchAt (i:=3) (j:=4) (F:=fun U V => []::[]::[]::U::V::[]::[]::[]::[]::[]::[]::[]::u::[]::r)
    ⟨fun V => ⟨[[],[],[]],V::[]::[]::[]::[]::[]::[]::[]::u::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[],[],U],[]::[]::[]::[]::[]::[]::[]::u::[]::r,rfl,fun _ => rfl⟩⟩ (g) ([]) (leng)
  have h9 := saveAt (i:=12) (j:=3) (F:=fun U V => []::[]::[]::V::g::[]::[]::[]::[]::[]::[]::[]::U::[]::r)
    ⟨fun V => ⟨[[],[],[],V,g,[],[],[],[],[],[],[]],[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[],[]],g::[]::[]::[]::[]::[]::[]::[]::U::[]::r,rfl,fun _ => rfl⟩⟩ (u) ([]) (lenu)
  have h10 := clearAt [[],[],[],packetWord (u) ([]),g,[],[],[],[],[],[],[]] (u) ([]::r) (lenu)
  have h11 := fetchAt (i:=3) (j:=2) (F:=fun U V => []::[]::V::U::g::[]::[]::[]::[]::[]::[]::[]::[]::[]::r)
    ⟨fun V => ⟨[[],[],V],g::[]::[]::[]::[]::[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[]],U::g::[]::[]::[]::[]::[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩⟩ (u) ([]) (lenu)
  exact h0.next (h1.next (h2.next (h3.next (h4.next (h5.next (h6.next (h7.next (h8.next (h9.next (h10.next (h11)))))))))))
#print axioms ArrangeOk
end SatReview.Gen.Hist.VM.Complete

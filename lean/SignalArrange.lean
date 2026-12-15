import SignalWriter
namespace SatReview.Gen.Hist.VM.Signal
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def ArrangeCode := wipe 2 ;; wipe 3 ;; wipe 4 ;; spill 15 2 ;; wipe 15 ;; fetch 2 4
def Arrange : Flow.Piece := ⟨ArrangeCode.code,Forge.price ArrangeCode⟩
def ArrangeInput (g i c z w j : Bits) (r : Bank) :=
  g::i::c::z::w::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::j::r
theorem ArrangeOk (g i c z w j : Bits) (r : Bank) :
    Executes Arrange (ArrangeInput g i c z w j r)
      (g::i::[]::[]::j::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r) := by
  let bank0 := ArrangeInput g i c z w j r
  let d := Flow.mass bank0
  have lenc : c.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenz : z.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenw : w.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenj : j.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  apply Flow.charge (p:=ArrangeCode)
  have h0 := clearAt [g,i] (c) (z::w::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::j::r) (lenc)
  have h1 := clearAt [g,i,[]] (z) (w::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::j::r) (lenz)
  have h2 := clearAt [g,i,[],[]] (w) ([]::[]::[]::[]::[]::[]::[]::[]::[]::[]::j::r) (lenw)
  have h3 := saveAt (i:=15) (j:=2) (F:=fun U V => g::i::V::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::U::r)
    ⟨fun V => ⟨[g,i,V,[],[],[],[],[],[],[],[],[],[],[],[]],r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i],[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::U::r,rfl,fun _ => rfl⟩⟩ (j) ([]) (lenj)
  have h4 := clearAt [g,i,packetWord (j) ([]),[],[],[],[],[],[],[],[],[],[],[],[]] (j) (r) (lenj)
  have h5 := fetchAt (i:=2) (j:=4) (F:=fun U V => g::i::U::[]::V::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r)
    ⟨fun V => ⟨[g,i],[]::V::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i,U,[]],[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩⟩ (j) ([]) (lenj)
  exact h0.next (h1.next (h2.next (h3.next (h4.next (h5)))))
#print axioms ArrangeOk
end SatReview.Gen.Hist.VM.Signal

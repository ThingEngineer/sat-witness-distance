import MatchRowPrepare
namespace SatReview.Gen.Hist.VM.MatchRow
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def ReleaseCode := wipe 1 ;; spill 7 2 ;; wipe 7 ;; fetch 2 1 ;; spill 5 2 ;; wipe 5 ;; fetch 2 8
def Release : Flow.Piece := ⟨ReleaseCode.code,Forge.price ReleaseCode⟩
def ReleaseInput (g a o i : Bits) (r : Bank) :=
  g::a::[]::[]::[]::o::[]::i::[]::r
theorem ReleaseOk (g a o i : Bits) (r : Bank) :
    Executes Release (ReleaseInput g a o i r)
      (g::i::[]::[]::[]::[]::[]::[]::o::r) := by
  let bank0 := ReleaseInput g a o i r
  let d := Flow.mass bank0
  have lena : a.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have leni : i.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have leno : o.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  apply Flow.charge (p:=ReleaseCode)
  have h0 := clearAt [g] (a) ([]::[]::[]::o::[]::i::[]::r) (lena)
  have h1 := saveAt (i:=7) (j:=2) (F:=fun U V => g::[]::V::[]::[]::o::[]::U::[]::r)
    ⟨fun V => ⟨[g,[],V,[],[],o,[]],[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,[]],[]::[]::o::[]::U::[]::r,rfl,fun _ => rfl⟩⟩ (i) ([]) (leni)
  have h2 := clearAt [g,[],packetWord (i) ([]),[],[],o,[]] (i) ([]::r) (leni)
  have h3 := fetchAt (i:=2) (j:=1) (F:=fun U V => g::V::U::[]::[]::o::[]::[]::[]::r)
    ⟨fun V => ⟨[g,V],[]::[]::o::[]::[]::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g],U::[]::[]::o::[]::[]::[]::r,rfl,fun _ => rfl⟩⟩ (i) ([]) (leni)
  have h4 := saveAt (i:=5) (j:=2) (F:=fun U V => g::i::V::[]::[]::U::[]::[]::[]::r)
    ⟨fun V => ⟨[g,i,V,[],[]],[]::[]::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i],[]::[]::U::[]::[]::[]::r,rfl,fun _ => rfl⟩⟩ (o) ([]) (leno)
  have h5 := clearAt [g,i,packetWord (o) ([]),[],[]] (o) ([]::[]::[]::r) (leno)
  have h6 := fetchAt (i:=2) (j:=8) (F:=fun U V => g::i::U::[]::[]::[]::[]::[]::V::r)
    ⟨fun V => ⟨[g,i],[]::[]::[]::[]::[]::V::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i,U,[],[],[],[],[]],r,rfl,fun _ => rfl⟩⟩ (o) ([]) (leno)
  exact h0.next (h1.next (h2.next (h3.next (h4.next (h5.next (h6))))))
#print axioms ReleaseOk
end SatReview.Gen.Hist.VM.MatchRow

import MatchRowMachine
namespace SatReview.Gen.Hist.VM.MatchRow
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def PrepareCode := spill 7 5 ;; wipe 7 ;; fetch 5 3 ;; spill 1 5 ;; wipe 1 ;; fetch 5 7 ;; spill 4 5 ;; wipe 4 ;; fetch 5 6 ;; spill 2 5 ;; wipe 2 ;; fetch 5 1 ;; spill 8 2 ;; wipe 8 ;; fetch 2 5
def Prepare : Flow.Piece := ⟨PrepareCode.code,Forge.price PrepareCode⟩
def PrepareInput (g i a p w o : Bits) (r : Bank) :=
  g::i::a::[]::p::[]::[]::w::o::r
theorem PrepareOk (g i a p w o : Bits) (r : Bank) :
    Executes Prepare (PrepareInput g i a p w o r)
      (g::a::[]::w::[]::o::p::i::[]::r) := by
  let bank0 := PrepareInput g i a p w o r
  let d := Flow.mass bank0
  have lenw : w.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have leni : i.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenp : p.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lena : a.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have leno : o.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  apply Flow.charge (p:=PrepareCode)
  have h0 := saveAt (i:=7) (j:=5) (F:=fun U V => g::i::a::[]::p::V::[]::U::o::r)
    ⟨fun V => ⟨[g,i,a,[],p,V,[]],o::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i,a,[],p],[]::U::o::r,rfl,fun _ => rfl⟩⟩ (w) ([]) (lenw)
  have h1 := clearAt [g,i,a,[],p,packetWord (w) ([]),[]] (w) (o::r) (lenw)
  have h2 := fetchAt (i:=5) (j:=3) (F:=fun U V => g::i::a::V::p::U::[]::[]::o::r)
    ⟨fun V => ⟨[g,i,a,V,p],[]::[]::o::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i,a],p::U::[]::[]::o::r,rfl,fun _ => rfl⟩⟩ (w) ([]) (lenw)
  have h3 := saveAt (i:=1) (j:=5) (F:=fun U V => g::U::a::w::p::V::[]::[]::o::r)
    ⟨fun V => ⟨[g],a::w::p::V::[]::[]::o::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,U,a,w,p],[]::[]::o::r,rfl,fun _ => rfl⟩⟩ (i) ([]) (leni)
  have h4 := clearAt [g] (i) (a::w::p::packetWord (i) ([])::[]::[]::o::r) (leni)
  have h5 := fetchAt (i:=5) (j:=7) (F:=fun U V => g::[]::a::w::p::U::[]::V::o::r)
    ⟨fun V => ⟨[g,[],a,w,p],[]::V::o::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,[],a,w,p,U,[]],o::r,rfl,fun _ => rfl⟩⟩ (i) ([]) (leni)
  have h6 := saveAt (i:=4) (j:=5) (F:=fun U V => g::[]::a::w::U::V::[]::i::o::r)
    ⟨fun V => ⟨[g,[],a,w],V::[]::i::o::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,[],a,w,U],[]::i::o::r,rfl,fun _ => rfl⟩⟩ (p) ([]) (lenp)
  have h7 := clearAt [g,[],a,w] (p) (packetWord (p) ([])::[]::i::o::r) (lenp)
  have h8 := fetchAt (i:=5) (j:=6) (F:=fun U V => g::[]::a::w::[]::U::V::i::o::r)
    ⟨fun V => ⟨[g,[],a,w,[]],V::i::o::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,[],a,w,[],U],i::o::r,rfl,fun _ => rfl⟩⟩ (p) ([]) (lenp)
  have h9 := saveAt (i:=2) (j:=5) (F:=fun U V => g::[]::U::w::[]::V::p::i::o::r)
    ⟨fun V => ⟨[g,[]],w::[]::V::p::i::o::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,[],U,w,[]],p::i::o::r,rfl,fun _ => rfl⟩⟩ (a) ([]) (lena)
  have h10 := clearAt [g,[]] (a) (w::[]::packetWord (a) ([])::p::i::o::r) (lena)
  have h11 := fetchAt (i:=5) (j:=1) (F:=fun U V => g::V::[]::w::[]::U::p::i::o::r)
    ⟨fun V => ⟨[g,V,[],w,[]],p::i::o::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g],[]::w::[]::U::p::i::o::r,rfl,fun _ => rfl⟩⟩ (a) ([]) (lena)
  have h12 := saveAt (i:=8) (j:=2) (F:=fun U V => g::a::V::w::[]::[]::p::i::U::r)
    ⟨fun V => ⟨[g,a,V,w,[],[],p,i],r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,a],w::[]::[]::p::i::U::r,rfl,fun _ => rfl⟩⟩ (o) ([]) (leno)
  have h13 := clearAt [g,a,packetWord (o) ([]),w,[],[],p,i] (o) (r) (leno)
  have h14 := fetchAt (i:=2) (j:=5) (F:=fun U V => g::a::U::w::[]::V::p::i::[]::r)
    ⟨fun V => ⟨[g,a],w::[]::V::p::i::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,a,U,w,[]],p::i::[]::r,rfl,fun _ => rfl⟩⟩ (o) ([]) (leno)
  exact h0.next (h1.next (h2.next (h3.next (h4.next (h5.next (h6.next (h7.next (h8.next (h9.next (h10.next (h11.next (h12.next (h13.next (h14))))))))))))))
#print axioms PrepareOk
end SatReview.Gen.Hist.VM.MatchRow

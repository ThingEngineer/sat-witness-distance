import AttemptAlign
namespace SatReview.Gen.Hist.VM.Attempt
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def TrimCode := wipe 2 ;; wipe 4 ;; spill 5 6 ;; wipe 5 ;; fetch 6 2
def Trim : Flow.Piece := ⟨TrimCode.code,Forge.price TrimCode⟩
def TrimInput (x z t a : Bits) (r : Bank) :=
  x::[]::z::[]::t::a::[]::r
theorem TrimOk (x z t a : Bits) (r : Bank) :
    Executes Trim (TrimInput x z t a r)
      (x::[]::a::[]::[]::[]::[]::r) := by
  let bank0 := TrimInput x z t a r
  let d := Flow.mass bank0
  have lenz : z.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lent : t.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lena : a.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  apply Flow.charge (p:=TrimCode)
  have h0 := clearAt [x,[]] (z) ([]::t::a::[]::r) (lenz)
  have h1 := clearAt [x,[],[],[]] (t) (a::[]::r) (lent)
  have h2 := saveAt (i:=5) (j:=6) (F:=fun U V => x::[]::[]::[]::[]::U::V::r)
    ⟨fun V => ⟨[x,[],[],[],[]],V::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[x,[],[],[],[],U],r,rfl,fun _ => rfl⟩⟩ (a) ([]) (lena)
  have h3 := clearAt [x,[],[],[],[]] (a) (packetWord (a) ([])::r) (lena)
  have h4 := fetchAt (i:=6) (j:=2) (F:=fun U V => x::[]::V::[]::[]::[]::U::r)
    ⟨fun V => ⟨[x,[],V,[],[],[]],r,rfl,fun _ => rfl⟩,
     fun U => ⟨[x,[]],[]::[]::[]::U::r,rfl,fun _ => rfl⟩⟩ (a) ([]) (lena)
  exact h0.next (h1.next (h2.next (h3.next (h4))))
#print axioms TrimOk
end SatReview.Gen.Hist.VM.Attempt

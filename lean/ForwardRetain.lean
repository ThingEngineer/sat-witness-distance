import ForwardExact
namespace SatReview.Gen.Hist.VM.Forward
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def RetainCode := spill 0 1 ;; fetch 1 14
def Retain : Flow.Piece := ⟨RetainCode.code,Forge.price RetainCode⟩
def RetainInput (g : Bits) (r : Bank) :=
  g::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r
theorem RetainOk (g : Bits) (r : Bank) :
    Executes Retain (RetainInput g r)
      (g::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::g::r) := by
  let bank0 := RetainInput g r
  let d := Flow.mass bank0

  have leng : g.length ≤ d := Flow.field (x:=bank0) (.head _)
  apply Flow.charge (p:=RetainCode)
  have h0 := saveAt (i:=0) (j:=1) (F:=fun U V => U::V::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r)
    ⟨fun V => ⟨[],V::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[U],[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩⟩ (g) ([]) (leng)
  have h1 := fetchAt (i:=1) (j:=14) (F:=fun U V => g::U::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::V::r)
    ⟨fun V => ⟨[g],[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::V::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,U,[],[],[],[],[],[],[],[],[],[],[],[]],r,rfl,fun _ => rfl⟩⟩ (g) ([]) (leng)
  exact h0.next (h1)
#print axioms RetainOk
end SatReview.Gen.Hist.VM.Forward

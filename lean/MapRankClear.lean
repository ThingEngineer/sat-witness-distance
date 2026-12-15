import MapRankChoice
namespace SatReview.Gen.Hist.VM.MapRank
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def ClearCode := wipe 0 ;; wipe 5
def Clear : Flow.Piece := ⟨ClearCode.code,Forge.price ClearCode⟩
def ClearInput (a w c z : Bits) (r : Bank) :=
  a::w::[]::[]::[]::c::[]::[]::z::[]::[]::[]::[]::[]::r
theorem ClearOk (a w c z : Bits) (r : Bank) :
    Executes Clear (ClearInput a w c z r)
      ([]::w::[]::[]::[]::[]::[]::[]::z::[]::[]::[]::[]::[]::r) := by
  let bank0 := ClearInput a w c z r
  let d := Flow.mass bank0
  have lena : a.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenc : c.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  apply Flow.charge (p:=ClearCode)
  have h0 := clearAt [] (a) (w::[]::[]::[]::c::[]::[]::z::[]::[]::[]::[]::[]::r) (lena)
  have h1 := clearAt [[],w,[],[],[]] (c) ([]::[]::z::[]::[]::[]::[]::[]::r) (lenc)
  exact h0.next (h1)
#print axioms ClearOk
end SatReview.Gen.Hist.VM.MapRank

import TabulatorLaunch
namespace SatReview.Gen.Hist.VM.Tabulator
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def FinishCode := wipe 6
def Finish : Flow.Piece := ⟨FinishCode.code,Forge.price FinishCode⟩
def FinishInput (m s k : Bits) (r : Bank) :=
  []::[]::[]::[]::[]::[]::m::s::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::k::r
theorem FinishOk (m s k : Bits) (r : Bank) :
    Executes Finish (FinishInput m s k r)
      ([]::[]::[]::[]::[]::[]::[]::s::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::k::r) := by
  let bank0 := FinishInput m s k r
  let d := Flow.mass bank0
  have lenm : m.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  apply Flow.charge (p:=FinishCode)
  have h0 := clearAt [[],[],[],[],[],[]] (m) (s::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::k::r) (lenm)
  exact h0
#print axioms FinishOk
end SatReview.Gen.Hist.VM.Tabulator

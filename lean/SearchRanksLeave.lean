import SearchRanksReplace
namespace SatReview.Gen.Hist.VM.SearchRanks
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def LeaveCode := wipe 6
def Leave : Flow.Piece := ⟨LeaveCode.code,Forge.price LeaveCode⟩
def LeaveInput (z p n y x t u : Bits) (r : Bank) :=
  []::[]::[]::[]::[]::[]::z::[]::[]::[]::[]::[]::[]::[]::p::n::y::x::t::u::r
theorem LeaveOk (z p n y x t u : Bits) (r : Bank) :
    Executes Leave (LeaveInput z p n y x t u r)
      ([]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::p::n::y::x::t::u::r) := by
  let bank0 := LeaveInput z p n y x t u r
  let d := Flow.mass bank0
  have lenz : z.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  apply Flow.charge (p:=LeaveCode)
  have h0 := clearAt [[],[],[],[],[],[]] (z) ([]::[]::[]::[]::[]::[]::[]::p::n::y::x::t::u::r) (lenz)
  exact h0
#print axioms LeaveOk
end SatReview.Gen.Hist.VM.SearchRanks

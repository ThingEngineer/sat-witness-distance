import DimensionsRun
namespace SatReview.Gen.Hist.VM.Dimensions
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
variable {α : Exponent} (P : Fitted.Plan α)
variable {n : Nat} (g : CNF n)
def fields (r : Bank) :=
  Roster.ticks (Fitted.base P g).r::
  Roster.ticks (TwinAxis.width P.b (Fitted.height P g))::
  Roster.ticks (Fitted.height P g)::
  Roster.ticks (Prune.gap P g)::
  Roster.ticks (2^(Fitted.base P g).r)::
  Roster.ticks (DetLoop.count P g)::
  Roster.ticks (Fitted.base P g).n::r

theorem agree (r : Bank) : data P (putCNF g []) r = fields P g r := by
  unfold data rounds padded rank bits axis D levels Schedule.span
  rw [countExact]
  rfl

def output (r : Bank) := cell ⟨[],putCNF g [],[],[]⟩ 0 [] (fields P g r)
theorem exactFields (r : Bank) :
    Executes (machine P) (startBank (putCNF g []) r) (output P g r) := by
  have u := produce P (putCNF g []) r
  unfold finish at u
  rw [agree] at u
  exact u
#print axioms agree
#print axioms exactFields
end SatReview.Gen.Hist.VM.Dimensions

import DetSeedAlign
namespace SatReview.Gen.Hist.VM.DetSeed
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
variable {α : Exponent} {n : Nat} (P : Fitted.Plan α) (g : CNF n)
def seed (a b c : Bits) := Flow.join build (align a b c)
def prepare := seed (Duplex.enc P.b) (Duplex.dim P.b) (Duplex.ticks P.b)
def machine := Flow.join (Dimensions.machine P) (prepare P)
def input (y : Bits) (r : Bank) := Dimensions.startBank y (blanks r)
theorem initialized (r : Bank) :
    Executes (prepare P) (Dimensions.output P g (blanks r)) (YieldWord.input P g r) := by
  let y := putCNF g []
  let j := (Fitted.base P g).r
  let k := (Fitted.base P g).n
  have a := buildOk y (tally (Schedule.span y)) (tally (Schedule.width y)) (tally (counts y).fst)
    (Roster.ticks (TwinAxis.width P.b (Fitted.height P g))) (Roster.ticks (Fitted.height P g))
    (Roster.ticks (Prune.gap P g)) (Roster.ticks (2^j)) (Roster.ticks (DetLoop.count P g)) j k r
  have e : markers j y = putCNF (Fitted.source P g) [] := pad g (parameters P.s P.b g)
  rw [e] at a
  exact Flow.link a (alignOk _ _ _ _ _ _ _ _ _ _ _ _ _ _ r)

theorem ready (r : Bank) :
    Executes (machine P) (input (putCNF g []) r) (YieldWord.input P g r) :=
  Flow.link (Dimensions.exactFields P g _) (initialized P g r)

def full (m : Program) := Flow.join (machine P) (YieldWord.machine P m)
theorem solve (m : Program) (w : Width g) (r : Bank) :
    Executes (full P m) (input (putCNF g []) r) (YieldWord.out (YieldWord.answer P m g) r) :=
  Flow.link (ready P g r) (YieldWord.recovered P m g w r)
#print axioms initialized
#print axioms ready
#print axioms solve
end SatReview.Gen.Hist.VM.DetSeed

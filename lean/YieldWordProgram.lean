import YieldWordTrim
namespace SatReview.Gen.Hist.VM.YieldWord
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
open SatReview.Gen.Hist.VM.Steady
variable {α : Exponent} {n : Nat} (P : Fitted.Plan α) (m : Program) (g : CNF n)
def input (r : Bank) := DetLoop.input P g (Roster.ticks (Fitted.base P g).n::r)
def finish := Flow.join Open (Flow.join Harvest.finish trim)
def machine := Flow.join (DetLoop.machine P m) finish
def answer := raw (classRecover P.s P.L P.b g m)
theorem arrange (r : Bank) :
    Executes Open (DetLoop.output P m g (Roster.ticks (Fitted.base P g).n::r))
      (Harvest.arranged (Fitted.base P g).n (Fitted.base P g).r (putCNF (Fitted.source P g) [])
        (YieldWord.last P m g) (putCNF g []::pad r)) :=
  OpenOk _ _ _ _ _ _ _ _ _ _ _ _ _ r
theorem recovered (w : Width g) (r : Bank) :
    Executes (machine P m) (input P g r) (out (YieldWord.answer P m g) r) := by
  have t := trimOk g (padded P m g) r
  rw [trimmed] at t
  exact Flow.link (DetLoop.execute P m g _ w)
    (Flow.link (arrange P m g r) (Flow.link (search P m g w _) t))
theorem exactRecovery (w : Width g) (r : Bank) (coins : Bits) :
    run (Flow.program (machine P m)) (VM.pack (arena (input P g r))) coins =
      (true,VM.pack (arena (out (YieldWord.answer P m g) r))) :=
  Flow.execute (recovered P m g w r) coins
#print axioms arrange
#print axioms recovered
#print axioms exactRecovery
end SatReview.Gen.Hist.VM.YieldWord

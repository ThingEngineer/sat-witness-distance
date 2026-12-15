import PruneAll
namespace SatReview.Gen.Hist.VM.Prune
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
variable {α : Exponent} {n : Nat} (P : Fitted.Plan α) (m : Program) (g : CNF n) (v : HistoryState)
def gap := Fitted.scaleOf P g ^ (P.L-3)
def tape := Prune.source (Fitted.stage P g v) (Solo.reply m (Fitted.stage P g v)) (gap P g)
def decision := cut cachedLoss (Fitted.bar P g) (Fitted.stage P g v) (classAnswer m (Fitted.stage P g v))
theorem cutoffMatch (d : Input) (D L i : Nat) :
    selected d i (Solo.reply m d) (D^(L-3)) =
      cut cachedLoss (cutoffLoss (wideGap D L)) d (classAnswer m d) i := by
  have e : (fun j : Fin (owners d).length => readBit (Solo.reply m d) j.val) = classAnswer m d := rfl
  unfold selected
  rw [e]
  rfl
theorem ruleOk : Prune.Correct (Prune.tape P m g v) (decision P m g v) := by
  intro i z r
  have a := Prune.correct (Fitted.stage P g v) (stageLayout (Fitted.layout P g) v)
    (Solo.reply m (Fitted.stage P g v)) (gap P g) (Aware.scoreValid P g v) i z r
  have e : selected (Fitted.stage P g v) i (Solo.reply m (Fitted.stage P g v)) (gap P g)
      = decision P m g v i := cutoffMatch m (Fitted.stage P g v) (Fitted.scaleOf P g) P.L i
  rw [← e]
  exact a
theorem decideAll (r : Bank) :
    Executes allRanks (SurveyVotes.input (Prune.tape P m g v) r)
      (SurveyVotes.output (Prune.tape P m g v) (decision P m g v) r) :=
  Prune.generate (ruleOk P m g v) r
theorem exact (r : Bank) (coins : Bits) :
    run (Flow.program allRanks) (VM.pack (arena (SurveyVotes.input (Prune.tape P m g v) r))) coins =
      (true,VM.pack (arena (SurveyVotes.output (Prune.tape P m g v) (decision P m g v) r))) :=
  Flow.execute (decideAll P m g v r) coins
#print axioms cutoffMatch
#print axioms ruleOk
#print axioms decideAll
#print axioms exact
end SatReview.Gen.Hist.VM.Prune

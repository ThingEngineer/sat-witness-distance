import CompleteRecord
namespace SatReview.Gen.Hist.VM.Complete
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def emitter : Piece := ⟨mainCode.code,Emit.linear⟩
def generator (q : Chance) (m : Program) := Flow.join (writer q m) Complete.emitter
variable {e : Nat}
theorem generated (g : CNF (e+1)) (q : Chance) (m : Program) (v : HistoryState)
    (h : Legal (Replay.params g q v) g) (sh : shrinking q (instanceAt q g) v)
    (l : fitsAddress q g) (r : Bank) :
    Executes (generator q m) (Survey.init g v r) (streams (Replay.params g q v) (pad r)) :=
  Flow.link (records g q m v h sh l r)
    (show Executes Complete.emitter (result (Replay.params g q v) r)
      (streams (Replay.params g q v) (pad r)) from compiled _ _)
theorem exactStreams (g : CNF (e+1)) (q : Chance) (m : Program) (v : HistoryState)
    (h : Legal (Replay.params g q v) g) (sh : shrinking q (instanceAt q g) v)
    (l : fitsAddress q g) (r : Bank) (coins : Bits) :
    run (Flow.program (generator q m)) (VM.pack (arena (Survey.init g v r))) coins =
      (true,VM.pack (arena (streams (Replay.params g q v) (pad r)))) :=
  Flow.execute (generated g q m v h sh l r) coins
def listing (q : Chance) (m : Program) := connect (generator q m).code streamReady
def bill (q : Chance) (m : Program) := Flow.joinFee (generator q m).clock streamSetup
theorem compactRun (g : CNF (e+1)) (q : Chance) (m : Program) (v : HistoryState)
    (h : Legal (Replay.params g q v) g) (sh : shrinking q (instanceAt q g) v)
    (l : fitsAddress q g) (r : Bank) :
    let a := arena (Survey.init g v r)
    Runs (listing q m) a ((Complete.bill q m).clock.bound (VM.pack a).length)
      (waiting (compact (Replay.params g q v)) [] (spare (pad r))) := by
  have u := generated g q m v h sh l r
  have p := streamReadyOk (Replay.params g q v) (pad r)
  have w := monotoneClock streamSetup (outputSpace (c:=(generator q m).clock) u)
  exact (u.thenRun (p.grow w)).grow ((Complete.bill q m).covers _)
#print axioms generated
#print axioms exactStreams
#print axioms compactRun
end SatReview.Gen.Hist.VM.Complete

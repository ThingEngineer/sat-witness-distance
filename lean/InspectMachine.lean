import InspectLink
namespace SatReview.Gen.Hist.VM.Inspect
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def allCode (q : Chance) (m : Program) :=
  Flow.join (Replay.pipeline q m) (Flow.join prepare Resolve.writer)
def finished (d : Input) (f : CNF d.n) (r : Bank) :=
  Resolve.output (req d f) (tapeAt d) (kept d f r)
variable {e : Nat}
theorem generated (g : CNF (e+1)) (q : Chance) (m : Program) (v : HistoryState)
    (h : Legal (Replay.params g q v) g) (sh : shrinking q (instanceAt q g) v) (r : Bank) :
    Executes (allCode q m) (Replay.entry g q v r) (finished (Replay.params g q v) g r) := by
  have b := prior g q v h
  have t := position (Replay.params g q v) g r b.right.signs b.left
  exact Flow.link (Replay.assembled g q m v h sh r)
    (Flow.link t (Resolve.writerRun b.right (kept (Replay.params g q v) g r)))

theorem exact (g : CNF (e+1)) (q : Chance) (m : Program) (v : HistoryState)
    (h : Legal (Replay.params g q v) g) (sh : shrinking q (instanceAt q g) v) (r : Bank)
    (coins : Bits) :
    run (Flow.program (allCode q m)) (VM.pack (arena (Replay.entry g q v r))) coins =
      (true,VM.pack (arena (finished (Replay.params g q v) g r))) :=
  Flow.execute (generated g q m v h sh r) coins

def listing := connect Replay.listing (connect prepare.code Resolve.code.code)
theorem same (q : Chance) (m : Program) : (allCode q m).code = listing := by
  rw [allCode,Replay.joinCode,Replay.joinCode,Replay.sameCode]
  rfl
#print axioms generated
#print axioms exact
#print axioms same
end SatReview.Gen.Hist.VM.Inspect

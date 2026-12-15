import BroadHistory
namespace SatReview.Gen.Hist.VM.Broad
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def prefixM (L : Nat) (c : Clock) := Flow.join Replay.initial (Flow.join Replay.build
  (Flow.join (history L c) (Flow.join Inspect.prepare (Flow.join Resolve.writer Signal.phase))))
variable (d : Input) (f : CNF d.n) (r : Bank) (L : Nat) (c : Clock)
def source := Start.beginAt [false] (putCNF f []) (historyBits (startStage d)) (Replay.space d.r r)
theorem info (h : Legal d f) (v : Series.Valid (Replay.job d) (prefixTape d) f L) :
    (Inspect.prog d).value.length = d.w ∧ Resolve.Legal (Inspect.req d f) (Inspect.tapeAt d) := by
  have t := Inspect.lastInfo v
  have l : (Inspect.prog d).value.length = d.w := t.left
  exact ⟨l,Nat.le_trans (Nat.le_add_right _ 2) (Nat.le_of_eq l.symm),t.right.left,
    rfl,rfl,h.width,t.right.right⟩
theorem signals (h : Legal d f) (v : Series.Valid (Replay.job d) (prefixTape d) f L)
    (a : LayoutOK d) (t : (ownerBits (owners d)).length ≤ c.bound (VM.pack r).length) :
    Executes (prefixM L c) (source d f r) (Signal.result d f r) := by
  have i := info d f L h v
  have p : Executes Replay.initial (source d f r)
      (Replay.prepared d.extra d.r (prefixTape d) (putCNF f []) (startStage d) r) :=
    Start.registerRun f (startStage d) [false] (Replay.space d.r r)
  have b := Replay.buildOk d.extra d.r (prefixTape d) (putCNF f []) (startStage d) r
  exact Flow.link p (Flow.link b (Flow.link (traced d f r L c v t)
    (Flow.link (Inspect.position d f r i.right.signs i.left)
    (Flow.link (Resolve.writerRun i.right (Inspect.kept d f r))
      (Signal.phaseOk d f r h.src i.right a)))))
#print axioms info
#print axioms signals
end SatReview.Gen.Hist.VM.Broad

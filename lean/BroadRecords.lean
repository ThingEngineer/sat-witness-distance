import BroadAlign
namespace SatReview.Gen.Hist.VM.Broad
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def extra (b : Gen.Block) (n : Nat) (r : Bank) :=
  Roster.ticks (TwinAxis.width b n)::Duplex.enc b::Duplex.dim b::Duplex.ticks b::Roster.ticks n::r
def pad (r : Bank) := []::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r
def writer (L : Nat) (c : Clock) := Flow.join (prefixM L c) (Flow.join Align (TwinAxis.device c))
variable (d : Input) (f : CNF d.n) (b : Gen.Block) (n : Nat) (r : Bank) (L : Nat) (c : Clock)
def entry := source d f (extra b n r)
theorem records (h : Legal d f) (v : Series.Valid (Replay.job d) (prefixTape d) f L)
    (a : LayoutOK d) (e : d.axes = TwinAxis.axes b n)
    (l : d.r = (TwinAxis.width b n + TwinAxis.width b n)+1) (w : Columns.rectangular b)
    (t : (ownerBits (owners d)).length ≤ c.bound (VM.pack r).length) :
    Executes (writer L c) (entry d f b n r) (TwinAxis.after d (pad r)) := by
  have k : (VM.pack r).length ≤ (VM.pack (extra b n r)).length := by
    unfold extra
    repeat apply Nat.le_trans _ (frameFits _ _).right
    exact Nat.le_refl _
  have j : (VM.pack r).length ≤ (VM.pack (pad r)).length := by
    unfold pad
    repeat apply Nat.le_trans _ (frameFits _ _).right
    exact Nat.le_refl _
  have p := signals d f (extra b n r) L c h v a (Nat.le_trans t (monotoneClock c k))
  have y : Executes Align (Signal.result d f (extra b n r)) (TwinAxis.before d f b n (pad r)) :=
    AlignOk _ _ _ _ _ _ _ _ _ _ r
  exact Flow.link p (Flow.link y (TwinAxis.emit d f b n (pad r) c h.src e l w
    (info d f L h v).right (Nat.le_trans t (monotoneClock c j))))
#print axioms records
end SatReview.Gen.Hist.VM.Broad

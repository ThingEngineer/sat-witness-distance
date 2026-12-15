import BroadStreams
namespace SatReview.Gen.Hist.VM.Broad
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def machine (L : Nat) (c : Clock) :=
  connect (generator L c).code streamReady
def priceOf (L : Nat) (c : Clock) :=
  Flow.joinFee (generator L c).clock streamSetup
def device (L : Nat) (c : Clock) := timedDevice (machine L c) (priceOf L c).clock
def tail (d : Input) (r : Bank) :=
  spare (Forward.data d::ownerBits (owners d)::saved r)
theorem finish {p : Piece} {x y : Bank} (z : Bank) (h : Executes p x y)
    (k : Runs streamReady (arena y) (streamSetup.bound (Flow.mass y)) z) :
    Runs (connect p.code streamReady) (arena x)
      ((Flow.joinFee p.clock streamSetup).clock.bound (Flow.mass x)) z := by
  have b := Runs.grow k (monotoneClock streamSetup (Flow.room h))
  exact (Runs.thenRun h b).grow ((Flow.joinFee p.clock streamSetup).covers (Flow.mass x))
theorem query (d : Input) (f : CNF d.n) (b : Gen.Block) (n : Nat) (r : Bank) (L : Nat) (c : Clock)
    (h : Legal d f) (v : Series.Valid (Replay.job d) (prefixTape d) f L)
    (a : LayoutOK d) (e : d.axes = TwinAxis.axes b n)
    (l : d.r = (TwinAxis.width b n + TwinAxis.width b n)+1) (w : Columns.rectangular b)
    (t : (ownerBits (owners d)).length ≤ c.bound (VM.pack r).length) (coins : Bits) :
    run (device L c) (VM.pack (arena (entry d f b n r))) coins =
      (true,VM.pack (waiting (compact d) [] (tail d r))) := by
  have p := generated d f b n r L c h v a e l w t
  have z := streamReadyOk d (Forward.data d::ownerBits (owners d)::saved r)
  exact timedDeviceRun (finish (waiting (compact d) [] (tail d r)) p z) (priceOf L c).clock (Nat.le_refl _) coins
#print axioms finish
#print axioms query
end SatReview.Gen.Hist.VM.Broad

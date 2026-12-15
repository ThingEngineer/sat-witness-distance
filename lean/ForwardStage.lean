import ForwardStreams
namespace SatReview.Gen.Hist.VM.Forward
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def saved (d : Input) (r : Bank) := Forward.data d::ownerBits (owners d)::pad r
def launch (a : Head) (t : Nat) (s : Bits) (v : HistoryState) (r : Bank) :=
  context a t s ++ arena (Survey.fromBits a.y (historyBits v) r)
def stage (q : Chance) (m : Program) :=
  connect (rebase 11 (generator q m).code) (streamStageCode q m)
def stageFee (q : Chance) (m : Program) :=
  Flow.joinFee (generator q m).clock (streamStageFee q m).clock
def device (q : Chance) (m : Program) := timedDevice (stage q m) (Forward.stageFee q m).clock
variable {e : Nat}
theorem stageRun (g : CNF (e+1)) (q : Chance) (m : Program) (v : HistoryState)
    (h : Legal (Replay.params g q v) g) (sh : shrinking q (instanceAt q g) v)
    (l : fitsAddress q g)
    (x j z s : Bits) (r : Bank) :
    let d := instanceAt q g
    let t := blockWidthFor q m d
    let a : Head := ⟨x,putCNF g [],z,j⟩
    let w := launch a t s v r
    Runs (stage q m) w ((Forward.stageFee q m).clock.bound (VM.pack w).length)
      (dock (replace a (z.drop t)) t s (Query.answer q m d v (z.take t) (spare (saved (Replay.params g q v) r)))) := by
  let d := instanceAt q g
  let t := blockWidthFor q m d
  let a : Head := ⟨x,putCNF g [],z,j⟩
  let c := (generator q m).clock
  have u := runSafe (context a t s) (generated g q m v h sh l r)
  have b := u.grow (monotoneClock c (packedTail (context a t s) (arena (Survey.init g v r))))
  have p := streamStageRun g q m v sh x j z s (saved (Replay.params g q v) r)
  have w := monotoneClock (streamStageFee q m).clock (outputSpace (c:=c) b)
  exact (b.thenRun (p.grow w)).grow ((Forward.stageFee q m).covers _)
theorem stageExact (g : CNF (e+1)) (q : Chance) (m : Program) (v : HistoryState)
    (h : Legal (Replay.params g q v) g) (sh : shrinking q (instanceAt q g) v)
    (l : fitsAddress q g)
    (x j z s : Bits) (r : Bank) (coins : Bits) :
    let d := instanceAt q g
    let t := blockWidthFor q m d
    let a : Head := ⟨x,putCNF g [],z,j⟩
    run (Forward.device q m) (VM.pack (launch a t s v r)) coins =
      (true,VM.pack (dock (replace a (z.drop t)) t s
        (Query.answer q m d v (z.take t) (spare (saved (Replay.params g q v) r))))) :=
  timedDeviceRun (stageRun g q m v h sh l x j z s r) (Forward.stageFee q m).clock
    (Nat.le_refl _) coins
#print axioms stageRun
#print axioms stageExact
end SatReview.Gen.Hist.VM.Forward

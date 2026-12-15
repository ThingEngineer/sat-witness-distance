import ForwardSuffix
namespace SatReview.Gen.Hist.VM.Forward
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def gates (d : Input) := (scoringLog (rankBus d.extra) d.r d.axes (cutoff d)).gates
def data (d : Input) := forward (Forward.gates d) [false]
theorem allowedSuffix (d : Input) (b : Gen.Block) (c : Nat) (e : d.axes = Panels.pairs b c) :
    legal (Forward.gates d) := by
  have h : Forward.gates d = Signal.records d.extra (cutoff d) (d.r-1) ++ Signal.rest d := rfl
  rw [h,Signal.rest,e]
  exact Forward.append (sequence _ _ _) (repeated _ _ _ _)
theorem split (d : Input) (f : CNF d.n) (h : d.source = unpack f) :
    Emit.encode (gatesFor d) (record d).value =
      outputBits (record d).value (tape (Forward.gates d)
        (boundary (Resolve.checked (Inspect.req d f)).value
          (tape (Resolve.logAll (Inspect.req d f)) (Inspect.tapeAt d)))) := by
  rw [Inspect.finishTape d f h,Inspect.lastGates,Signal.sameKey d f h,
    Inspect.readyTape,Resolve.records,tapeJoin]
  rfl
theorem extractOk (d : Input) (f : CNF d.n) (h : d.source = unpack f)
    (b : Gen.Block) (c : Nat) (e : d.axes = Panels.pairs b c) (r : Bank) :
    Executes machine (Emit.start (Emit.encode (gatesFor d) (record d).value) r)
      (Emit.ready [] (Forward.data d) (ownerBits (spares (record d).value)) r) := by
  rw [Forward.split d f h]
  exact runTape _ (allowedSuffix d b c e) _ _ _ _
#print axioms allowedSuffix
#print axioms split
#print axioms extractOk
end SatReview.Gen.Hist.VM.Forward

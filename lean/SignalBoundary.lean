import SignalArrange
namespace SatReview.Gen.Hist.VM.Signal
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
theorem sameKey (d : Input) (f : CNF d.n) (h : d.source = unpack f) :
    Inspect.nextKey d f = cutoff d := by
  have t : cutoff d = (checkAll d).next := rfl
  have c : constants d.extra = consts d.extra := constantsAt _
  rw [t,checkAll,restoreAll,(comparatorNames d).left,c,h]
  rfl
def afterSignals (d : Input) (f : CNF d.n) :=
  produced d.extra (cutoff d) (d.r-1) (Inspect.readyTape d f)
def rest (d : Input) := (terminalsLog (addressBus d) d.axes (converted d).next).gates
theorem remaining (d : Input) (f : CNF d.n) (h : d.source = unpack f) :
    Emit.encode (gatesFor d) (record d).value =
      outputBits (record d).value (tape (rest d) (afterSignals d f)) := by
  have t : Inspect.lastGates d f = records d.extra (Inspect.nextKey d f) (d.r-1) ++
      (terminalsLog (signals d.extra (Inspect.nextKey d f) (d.r-1)).reverse d.axes
        (conversions (rankBus d.extra) (d.r-1) (Inspect.nextKey d f)).next).gates := rfl
  rw [Inspect.finishTape d f h,t,sameKey d f h,tapeJoin]
  rfl
#print axioms sameKey
#print axioms remaining
end SatReview.Gen.Hist.VM.Signal

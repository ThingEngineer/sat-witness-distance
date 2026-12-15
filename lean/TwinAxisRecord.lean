import TwinAxisMachine
namespace SatReview.Gen.Hist.VM.TwinAxis
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
variable (d : Input) (f : CNF d.n) (b : Gen.Block) (n : Nat) (r : Bank)
def before (d : Input) (f : CNF d.n) (b : Gen.Block) (n : Nat) (r : Bank) :=
  Addressing.input (Signal.afterSignals d f) (Signal.digit (converted d).next)
    (Signal.data (converted d).value) (TwinAxis.width b n) 1 (trail b n r)
def after (d : Input) (r : Bank) :=
  Emit.start (Emit.encode (gatesFor d) (record d).value) (pad r)
theorem encoding (h : d.source = unpack f) (e : d.axes = axes b n)
    (l : (addressBus d).length = TwinAxis.width b n + TwinAxis.width b n) :
    Emit.encode (gatesFor d) (record d).value =
      outputBits (TwinAxis.done b (addressBus d) (converted d).next n).value
        (printed b (addressBus d) (converted d).next n (Signal.afterSignals d f)) := by
  have k : (record d).value = (terminals (addressBus d) d.axes (converted d).next).value := rfl
  have v := full b (addressBus d) (converted d).next n (Signal.afterSignals d f) l
  rw [Signal.remaining d f h,k,Signal.rest,e,v.left,v.right]
def device (c : Clock) := Flow.join Addressing.device (machine (applyBudget (lin 18 1).clock (accounts c)).clock)
theorem emit (c : Clock) (h : d.source = unpack f) (e : d.axes = axes b n)
    (l : d.r = (TwinAxis.width b n + TwinAxis.width b n)+1)
    (w : Columns.rectangular b) (u : Resolve.Legal (Inspect.req d f) (Inspect.tapeAt d))
    (t : (ownerBits (owners d)).length ≤ c.bound (VM.pack r).length) :
    Executes (device c) (before d f b n r) (after d r) := by
  have a : (addressBus d).length = TwinAxis.width b n + TwinAxis.width b n := by rw [busSize,l]; rfl
  have j := encoding d f b n h e a
  have m := Emit.sizeAt d
  rw [j] at m
  have k := Nat.le_trans (outputBounds _ _).right.left m
  have z := Nat.le_trans k (Nat.le_trans (Nat.succ_le_succ (Nat.mul_le_mul_left 18 t))
    (Nat.le_trans ((lin 18 1).covers _) ((applyBudget (lin 18 1).clock (accounts c)).covers _)))
  have p := generated b (addressBus d) (converted d).next n (Signal.afterSignals d f) r _
    (Addressing.fresh d f h u) a w (Addressing.positive d) z
  have s : (converted d).value.length = (TwinAxis.width b n + TwinAxis.width b n)*1 := by
    rw [Nat.mul_one,← a,addressBus,Grove.reverseSize]
  rw [after,j]
  exact Flow.link (Addressing.generated _ _ _ _ _ _ s) p
#print axioms encoding
#print axioms emit
end SatReview.Gen.Hist.VM.TwinAxis

import AddressingPosition
namespace SatReview.Gen.Hist.VM.Addressing
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
theorem positive (d : Input) : Tile.signed (addressBus d) := by
  have h (k : Nat) : Tile.signed (Signal.signals d.extra (cutoff d) k) := by
    induction k with
    | zero => intro x hx; cases hx
    | succ k ih =>
      rw [Signal.outputStep]
      intro x hx
      cases hx with
      | head => rfl
      | tail _ v => exact ih x v
  intro x hx
  cases (revMember x (converted d).value []).mp hx with
  | inl v => exact h (d.r-1) x v
  | inr v => cases v
theorem fresh (d : Input) (f : CNF d.n) (h : d.source = unpack f)
    (u : Resolve.Legal (Inspect.req d f) (Inspect.tapeAt d)) :
    (converted d).next ≤ (Signal.afterSignals d f).length := by
  have a := Inspect.freshBound d f u
  rw [Signal.sameKey d f h] at a
  have v : Meter (conversions (rankBus d.extra) (d.r-1)) := by
    unfold conversions
    apply stepM
    exact fun _ _ => seqM (convertM _) (fun _ => unitM _)
  exact Cross.keepKeys v (stepsLog (p:=Signal.step d.extra) (x:=[]) (Signal.logs d.extra) _) a
theorem takeBoth (g i : Bits) (xs : Signals) (k c : Nat) (r : Bank)
    (h : xs.length = (k+k)*c) (l : k ≤ xs.length) :
    Executes (Flow.join device takeOne) (Addressing.input g i (Signal.data xs) k c r)
      (divided g i xs.reverse k c r) :=
  Flow.link (generated g i xs k c r h) (groupOk _ _ _ _ _ _ (by rw [Grove.reverseSize]; exact l))
#print axioms positive
#print axioms fresh
#print axioms takeBoth
end SatReview.Gen.Hist.VM.Addressing

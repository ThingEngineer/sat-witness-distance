import DividerCover
namespace SatReview.Gen.Hist.VM.Divider
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial
theorem registerExact {a : Plan} {g : Bits} (h : Framed a g) (r : Bank) :
    Runs divideCode.code (arena (inletD a g r)) (dividerFee.clock.bound (mass a g r))
      (arena (endD a g r)) :=
  (generate (capacityOk h r) g r).sound.grow
    (Nat.le_trans (divideCode.paid.covers (capacity (mass a g r))) (dividerFee.covers _))

theorem machineExact {a : Plan} {g : Bits} (h : Framed a g) (r : Bank) (coins : Bits) :
    run deviceD (VM.pack (arena (inletD a g r))) coins =
      (true,VM.pack (arena (endD a g r))) :=
  timedDeviceRun (registerExact h r) dividerFee.clock (Nat.le_refl _) coins

theorem meaning {a : Plan} {g : Bits} (h : Framed a g) (env : Env)
    (zero : readW env (consts a.e).zero = false)
    (one : readW env (consts a.e).one = true)
    (pos : 0 < a.b) (fit : 2*a.b ≤ 2^widthD a)
    (ok : valid env (Emit.expand (traceD a))) :
    let qr := (resultD a).value
    qr.snd.length = widthD a ∧ unsigned env qr.snd < a.b ∧
      a.b * unsigned env qr.fst + unsigned env qr.snd = unsigned env a.x := by
  have eqn : Emit.expand (traceD a) = (resultD a).rows :=
    (divideLog (consts a.e) (widthD a) a.b a.x a.i).agrees
  rw [eqn] at ok
  exact quotientCorrect (consts a.e) env (widthD a) a.b a.x a.i zero one pos fit h.exactLength ok
#print axioms registerExact
#print axioms machineExact
#print axioms meaning
end SatReview.Gen.Hist.VM.Divider

import MeasureRisk
namespace SatReview.Gen.Hist.VM.Measure
open Names Iso Aff OutputLaw
theorem all {t n : Nat} {f g : Response} {E : Bits → Prop} (a : Same t f n g)
    (d : ∀ y, E y ∨ ¬ E y) (h : ∀ b : Bits, b.length = t → E (f b)) :
    ∀ b : Bits, b.length = n → E (g b) := by
  cases Measure.transfer a d (constant _ _ h) with
  | intro j p =>
    have z := p.right
    have l : 0 < tapes t := by rw [tapeCard]; exact powPos _
    rw [Nat.mul_comm (tapes n)] at z
    have w := Nat.le_antisymm (Nat.le_of_mul_le_mul_left (Nat.le_of_eq z) l)
      (Nat.le_of_mul_le_mul_left (Nat.le_of_eq z.symm) l)
    rw [w] at p
    exact every n _ p.left

open TapeTM
theorem translateLaw (m : Program) (x : Bits) :
    Same (fuel m x) (fun b => (run m x b).snd) ((translate m).clock.bound x.length)
      (fun b => (TapeTM.result (translate m) x b).snd) := by
  rw [budget]
  let t := fuel m x
  intro p
  let f := fun b => p (run m x b).snd
  let g := fun b => p (TapeTM.result (translate m) x b).snd
  have z := doubleCount t (tallyBits f t)
  have w := tallyTransport (loc t) (fun b => f (thin b) = true) (fun b => g b = true)
    (by intro b _; dsimp only; rw [exactRun]; exact Iff.rfl) _ z
  have l : score (loc t) p (fun b => (TapeTM.result (translate m) x b).snd) =
      tapes t * score t p (fun b => (run m x b).snd) :=
    tallyUnique _ _ _ _ (tallyBits g _) w
  have r : tapes (loc t) = tapes t*tapes t := by rw [locEq,twiceN,tapeMul]
  rw [l,r,Rank.reassoc]

theorem importLaw (m : TapeTM.Machine) (x : Bits) :
    Same (m.clock.bound x.length) (fun b => (TapeTM.result m x b).snd)
      (fuel (TMCall.machineOut m) x) (fun b => (run (TMCall.machineOut m) x b).snd) :=
  by
    unfold TMCall.machineOut
    exact Measure.physical (TMCall.client m x)
#print axioms all
#print axioms translateLaw
#print axioms importLaw
end SatReview.Gen.Hist.VM.Measure

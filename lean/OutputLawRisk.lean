import OutputLawDriver
namespace SatReview.Gen.Hist.VM.OutputLaw
open Names Iso Aff
variable {c d : Clock} {P : Listing} {k : Nat} {x : Bits} {f : Response}
theorem empty (a : Client c d P k x f) :
    (run (driver c d P k) x []).snd = f (tally (c.bound x.length)) :=
  (law a).empty _ (Nat.le_refl _)

theorem transfer (a : Client c d P k x f) (test : Event) (D : Nat)
    (r : D*failures (c.bound x.length) (fun b => test (f b)) ≤ tapes (c.bound x.length)) :
    let m := driver c d P k
    D*failures (fuel m x) (fun b => test (run m x b).snd) ≤ tapes (fuel m x) := by
  let m := driver c d P k
  let t := c.bound x.length
  let n := fuel m x
  let g := fun b => test (run m x b).snd
  let h := fun b => test (f b)
  have e : tapes t * failures n g = tapes n * failures t h :=
    (law a).counts n (Nat.le_refl _) (fun y => !test y)
  have u : tapes t * (D*failures n g) ≤ tapes t * tapes n := by
    rw [rotateProduct,e,rotateProduct D,Nat.mul_comm (tapes t)]
    exact Nat.mul_le_mul_left _ r
  cases Nat.lt_or_ge (tapes n) (D*failures n g) with
  | inr l => exact l
  | inl l =>
    have p : 0 < tapes t := by rw [tapeCard]; exact powPos _
    exact False.elim (Nat.not_le_of_gt (Nat.mul_lt_mul_of_pos_left l p) u)
#print axioms empty
#print axioms transfer
end SatReview.Gen.Hist.VM.OutputLaw

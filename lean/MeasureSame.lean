import TMCallLanguages
namespace SatReview.Gen.Hist.VM.Measure
open Names Iso Aff OutputLaw
def Same (t : Nat) (f : Response) (n : Nat) (g : Response) :=
  ∀ p : Event, tapes t * score n p g = tapes n * score t p f
variable {t n u : Nat} {f g h : Response}
theorem identity (t : Nat) (f : Response) : Same t f t f := fun _ => rfl
theorem compose (a : Same t f n g) (b : Same n g u h) : Same t f u h := by
  intro p
  have l : 0 < tapes n := by rw [tapeCard]; exact powPos _
  have e : tapes n*(tapes t*score u p h) = tapes n*(tapes u*score t p f) := by
    rw [rotateProduct,b p,rotateProduct (tapes n),← a p,rotateProduct (tapes t)]
  exact Nat.le_antisymm (Nat.le_of_mul_le_mul_left (Nat.le_of_eq e) l)
    (Nat.le_of_mul_le_mul_left (Nat.le_of_eq e.symm) l)

theorem map (a : Same t f n g) (k : Bits → Bits) :
    Same t (fun b => k (f b)) n (fun b => k (g b)) :=
  fun p => a (fun y => p (k y))

theorem padded (f : Response) (l : t ≤ n) :
    Same t f n (fun b => f (b.take t)) := by
  intro p
  have e : score n p (fun b => f (b.take t)) = score t p f * tapes (n-t) :=
    coinPadding l (fun b => bit (p (f b)))
  rw [e,Nat.mul_comm (score t p f),← Rank.reassoc,← tapeMul,widthSplit l]

theorem physical {c d : Clock} {P : Listing} {k : Nat} {x : Bits}
    (a : Client c d P k x f) :
    let m := OutputLaw.driver c d P k
    Same (c.bound x.length) f (fuel m x) (fun b => (run m x b).snd) :=
  (OutputLaw.law a).counts _ (Nat.le_refl _)
#print axioms identity
#print axioms compose
#print axioms map
#print axioms padded
#print axioms physical
end SatReview.Gen.Hist.VM.Measure

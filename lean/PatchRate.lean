import PatchDetect
namespace SatReview.Gen.Hist.VM.Patch
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
theorem detectRate (E : Bits → Prop) (dec : ∀ y, E y ∨ ¬E y)
    (t : Nat) (f : OutputLaw.Response) (u v : Nat)
    (h : AtLeast u v t (fun b => E (f b))) :
    ∃ p : Event, (∀ y, p y = true → E y) ∧ u*tapes t ≤ v*OutputLaw.score t p f := by
  cases detector E dec t f with
  | intro p a =>
    cases h with
    | intro k w =>
      have z := tallyTransport t (fun b => E (f b)) (fun b => p (f b) = true)
        (fun b e => ⟨a.right b e,a.left _⟩) k w.left
      have r := tallyUnique _ _ _ _ z (tallyBits (fun b => p (f b)) t)
      exact ⟨p,a.left,by rw [r] at w; exact w.right⟩

theorem scale {t n u v a b : Nat} (h : u*tapes t ≤ v*a)
    (e : tapes t*b = tapes n*a) : u*tapes n ≤ v*b := by
  have l : tapes t*(u*tapes n) ≤ tapes t*(v*b) := by
    rw [rotateProduct,Nat.mul_comm (tapes t) (tapes n),rotateProduct u,
      rotateProduct (tapes t) v,e,rotateProduct v]
    exact Nat.mul_le_mul_left _ h
  cases Nat.lt_or_ge (v*b) (u*tapes n) with
  | inr r => exact r
  | inl r =>
    have q : 0 < tapes t := by rw [tapeCard]; exact powPos _
    exact False.elim (Nat.not_le_of_gt (Nat.mul_lt_mul_of_pos_left r q) l)

theorem transport {c d : Clock} {P : Listing} {k : Nat} {x : Bits} {f : OutputLaw.Response}
    (h : OutputLaw.Client c d P k x f) (E : Bits → Prop) (dec : ∀ y, E y ∨ ¬E y)
    {u v : Nat} (a : AtLeast u v (c.bound x.length) (fun b => E (f b))) :
    let m := OutputLaw.driver c d P k
    AtLeast u v (fuel m x) (fun b => E (run m x b).snd) := by
  let m := OutputLaw.driver c d P k
  let n := fuel m x
  cases detectRate E dec _ f u v a with
  | intro p w =>
    cases tallyExists n (fun b => E (run m x b).snd) (fun b => dec _) with
    | intro j z =>
      have l := scale w.right ((OutputLaw.law h).counts n (Nat.le_refl _) p)
      have e := Reverse.countLower z (fun b => p (run m x b).snd) (fun _ => w.left _)
      exact ⟨j,z,Nat.le_trans l (Nat.mul_le_mul_left v e)⟩
#print axioms detectRate
#print axioms scale
#print axioms transport
end SatReview.Gen.Hist.VM.Patch

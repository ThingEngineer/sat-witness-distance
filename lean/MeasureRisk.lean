import MeasureEvent
namespace SatReview.Gen.Hist.VM.Measure
open Names Iso Aff OutputLaw
variable {t n : Nat} {f g : Response} {E : Bits → Prop}
theorem risk (a : Same t f n g) (d : ∀ y, E y ∨ ¬ E y) {D : Nat}
    (h : Risk D t (fun b => E (f b))) : Risk D n (fun b => E (g b)) := by
  cases h with
  | intro i z =>
    cases z with
    | intro u w =>
      cases Measure.transfer a d w.left with
      | intro j p =>
        cases Nat.le.dest (tallyBound _ _ _ p.left) with
        | intro v e =>
          refine ⟨j,v,p.left,e,?_⟩
          have l : tapes t*v ≤ tapes n*u := by
            apply Hist.plusCancel (a:=tapes t*j)
            rw [← Nat.mul_add,e,p.right,← Nat.mul_add,w.right.left,Nat.mul_comm]
            exact Nat.le_refl _
          have q : 0 < tapes t := by rw [tapeCard]; exact powPos _
          apply Nat.le_of_mul_le_mul_left _ q
          rw [rotateProduct,Nat.mul_comm (tapes t) (tapes n)]
          exact Nat.le_trans (Nat.mul_le_mul_left D l) (by
            rw [rotateProduct]; exact Nat.mul_le_mul_left _ w.right.right)

theorem constant (k : Nat) (E : Bits → Prop) (h : ∀ b : Bits, b.length = k → E b) :
    Tally k E (tapes k) := by
  induction k generalizing E with
  | zero => exact Or.inl ⟨h [] rfl,rfl⟩
  | succ k ih => exact ⟨_,_,ih (fun b => E (false::b)) (fun b e => h _ (congrArg Nat.succ e)),
      ih (fun b => E (true::b)) (fun b e => h _ (congrArg Nat.succ e)),rfl⟩

theorem every (k : Nat) (E : Bits → Prop) (h : Tally k E (tapes k)) :
    ∀ b : Bits, b.length = k → E b := by
  induction k generalizing E with
  | zero =>
    intro b e
    cases b with
    | cons _ _ => cases e
    | nil =>
      rw [Tally] at h
      cases h with
      | inl v => exact v.left
      | inr v => cases v.right
  | succ k ih =>
    rw [Tally,tapes] at h
    cases h with
    | intro i q =>
      cases q with
      | intro j p =>
        have u := tallyBound _ _ _ p.left
        have v := tallyBound _ _ _ p.right.left
        have e : tapes k ≤ i := by
          apply Hist.plusCancel (a:=tapes k)
          rw [Nat.add_comm (tapes k) i,p.right.right]
          exact Nat.add_le_add_left v _
        have m := Nat.le_antisymm u e
        have l := p.right.right
        rw [m] at l
        have r : tapes k = j := Nat.le_antisymm (Hist.plusCancel (Nat.le_of_eq l))
          (Hist.plusCancel (Nat.le_of_eq l.symm))
        rw [m,← r] at p
        intro b t
        cases b with
        | nil => cases t
        | cons c b =>
          cases c with
          | false => exact ih _ p.left b (Nat.succ.inj t)
          | true => exact ih _ p.right.left b (Nat.succ.inj t)
#print axioms risk
#print axioms constant
#print axioms every
end SatReview.Gen.Hist.VM.Measure

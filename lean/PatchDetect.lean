import IntakeMain
namespace SatReview.Gen.Hist.VM.Patch
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def Covers (E : Bits → Prop) (t : Nat) (f : OutputLaw.Response) (p : Event) :=
  (∀ y, p y = true → E y) ∧ ∀ b : Bits, b.length = t → E (f b) → p (f b) = true

theorem detector (E : Bits → Prop) (dec : ∀ y, E y ∨ ¬E y)
    (t : Nat) (f : OutputLaw.Response) : ∃ p, Covers E t f p := by
  induction t generalizing f with
  | zero =>
    cases dec (f []) with
    | inl h =>
      refine ⟨fun y => decide (y = f []),?_,?_⟩
      · intro y a
        rw [of_decide_eq_true a]
        exact h
      · intro b e _
        cases b with
        | nil => exact decide_eq_true rfl
        | cons _ _ => cases e
    | inr h =>
      refine ⟨fun _ => false,?_,?_⟩
      · intro _ e; cases e
      intro b e a
      cases b with
      | nil => exact False.elim (h a)
      | cons _ _ => cases e
  | succ t ih =>
    cases ih (fun b => f (false::b)) with
    | intro p a =>
      cases ih (fun b => f (true::b)) with
      | intro q c =>
        refine ⟨fun y => p y || q y,?_,?_⟩
        · intro y l
          dsimp only at l
          cases e : p y with
          | true => exact a.left _ e
          | false => rw [e] at l; exact c.left _ l
        · intro b e u
          cases b with
          | nil => cases e
          | cons v b =>
            dsimp only
            cases v with
            | false =>
              have w : p (f (false::b)) = true := a.right b (Nat.succ.inj e) u
              rw [w]; rfl
            | true =>
              have w : q (f (true::b)) = true := c.right b (Nat.succ.inj e) u
              rw [w]; cases p (f (true::b)) <;> rfl
#print axioms detector
end SatReview.Gen.Hist.VM.Patch

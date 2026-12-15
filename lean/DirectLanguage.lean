import DirectGreatest
namespace SatReview.Gen.Hist.VM.Direct
open Names Iso Aff Selector
theorem inRange {y z : Bits} (a : verifies y z) :
    z.length = leading y ∧ val z < 2^leading y := by
  cases (verifiesIff y z).mp a with
  | intro g h =>
    have u : leading y = z.length := by rw [h.left]; exact leadingUnary _ _
    rw [u]
    exact ⟨rfl,valUpper _⟩

theorem greatest {y b w : Bits} (e : recover y b = .hit w) :
    verifies y w ∧ ∀ z, verifies y z → val z ≤ val w := by
  have h : Best y (leading y) (2^leading y) (recover y b) := maximum _ _ _ _ (Nat.le_refl _)
  rw [e,Best] at h
  exact ⟨h.right.right.left,
    fun z a => h.right.right.right z (inRange a).left (inRange a).right a⟩

theorem rejectIff (y b : Bits) : recover y b = .miss b ↔ ¬ satLanguage y := by
  constructor
  · intro m a
    have h : Best y (leading y) (2^leading y) (recover y b) := maximum _ _ _ _ (Nat.le_refl _)
    rw [m,Best] at h
    cases a with
    | intro n a =>
      cases a with
      | intro g z =>
        cases z.right.right with
        | intro w u =>
          have v := (onAssignment g w []).mpr ⟨z.right.left,u⟩
          rw [← z.left] at v
          have t := (satVerifierLaw _ _ _).mp v
          exact h _ (inRange t).left (inRange t).right t
  · intro a
    cases e : recover y b with
    | miss z => rw [untouched _ _ _ e]
    | hit w =>
      have h := (satVerifierLaw y w []).mpr (greatest e).left
      exact False.elim (a (verifierSound _ _ _ h))
#print axioms inRange
#print axioms greatest
#print axioms rejectIff
end SatReview.Gen.Hist.VM.Direct

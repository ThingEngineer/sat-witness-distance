import QueryLink
namespace SatReview.Gen.Hist.VM.Query
open Names Iso Aff Selector Schedule
variable {P : Listing} {s u : Config} {n D : Nat}
theorem cursorRoute (r : Route P s n u) (h : fits D s n) :
    ∃ d, d ≤ rate D*n ∧ Path (linkedCode P) (cursor P s) d (cursor P u) := by
  induction r with
  | stay => exact ⟨_,Nat.le_refl _,Path.stay _⟩
  | one t =>
    cases cursorStep t with
    | intro i l =>
      rw [Nat.mul_one]
      exact ⟨i,Nat.le_trans l.left (rateMono (Nat.le_trans (Nat.le_add_right _ _) h)),l.right⟩
  | join a _ ih jh =>
    have l := fitsParts h
    cases ih l.left with
    | intro i v =>
      cases jh (Nat.le_trans (Nat.add_le_add_right (routeSize a) _) l.right) with
      | intro j w =>
        rw [Nat.mul_add]
        exact ⟨_,Nat.add_le_add v.left w.left,v.right.join w.right⟩
  | weaken _ e ih =>
    cases ih (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 4 e) _) h) with
    | intro i v => exact ⟨_,Nat.le_trans v.left (Nat.mul_le_mul_left _ e),v.right⟩

theorem entryZero (P : Listing) (x : Bank) :
    cursor P ⟨0,x⟩ = ⟨0,pack x,[]⟩ := by cases P <;> rfl
#print axioms cursorRoute
#print axioms entryZero
end SatReview.Gen.Hist.VM.Query

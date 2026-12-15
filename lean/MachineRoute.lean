import LogicalSteps
namespace SatReview.Gen.Hist.VM
open Names
inductive Route (P : Listing) : Config → Nat → Config → Prop where
  | stay (s : Config) : Route P s 0 s
  | one {s u : Config} : Step P s u → Route P s 1 u
  | join {s u v : Config} {a b : Nat} :
      Route P s a u → Route P u b v → Route P s (a+b) v
  | weaken {s u : Config} {a b : Nat} : Route P s a u → a ≤ b → Route P s b u

def fits (D : Nat) (s : Config) (n : Nat) := size s + 4*n ≤ D

variable {P : Listing} {s u : Config} {n D : Nat}
theorem fitsParts {a b : Nat} (h : fits D s (a+b)) :
    fits D s a ∧ size s + 4*a + 4*b ≤ D := by
  unfold fits at h
  rw [Nat.mul_add,← Nat.add_assoc] at h
  exact ⟨Nat.le_trans (Nat.le_add_right _ _) h,h⟩

theorem rateMono {d : Nat} (h : d ≤ D) : rate d ≤ rate D :=
  Nat.add_le_add (Nat.add_le_add_right h _) h

theorem routeSize (r : Route P s n u) : size u ≤ size s + 4*n := by
  induction r with
  | stay => exact Nat.le_refl _
  | one h => rw [Nat.mul_one]; exact growth h
  | join _ _ ih jh =>
    rw [Nat.mul_add,← Nat.add_assoc]
    exact Nat.le_trans jh (Nat.add_le_add_right ih _)
  | weaken _ h ih => exact Nat.le_trans ih (Nat.add_le_add_left (Nat.mul_le_mul_left 4 h) _)

theorem routePath (k : Nat) (r : Route P s n u) (h : fits D s n) :
    ∃ d, d ≤ rate D*n ∧ Path (compile k P) (physical k P s) d (physical k P u) := by
  induction r with
  | stay => exact ⟨_,Nat.le_refl _,Path.stay _⟩
  | one t =>
    cases oneStep k t with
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
#print axioms fitsParts
#print axioms rateMono
#print axioms routeSize
#print axioms routePath
end SatReview.Gen.Hist.VM

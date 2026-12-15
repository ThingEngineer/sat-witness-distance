import Coins

namespace SatReview
variable {n : Nat}

def pushBit (b : Bool) (w : Word n) : Word (n+1)
  | ⟨0, _⟩ => b
  | ⟨i+1, h⟩ => w ⟨i, Nat.lt_of_succ_lt_succ h⟩

theorem reassemble (w : Word (n+1)) (i : Fin (n+1)) :
    w i = pushBit (w ⟨0,Nat.zero_lt_succ n⟩) (fun j : Fin n => w j.succ) i := by
  cases i with
  | mk i h => cases i <;> rfl

-- Constructive exhaustive search. No running time claim.
theorem wordCases (k : Nat) (P : Word k → Prop)
    (loc : ∀ v w, (∀ i, v i = w i) → P v → P w)
    (test : ∀ w, P w ∨ ¬P w) : (∃ w, P w) ∨ ¬(∃ w, P w) := by
  induction k with
  | zero =>
    cases test (fun _ => false) with
    | inl p => exact Or.inl ⟨_, p⟩
    | inr p =>
      apply Or.inr
      intro ex
      cases ex with
      | intro w h =>
        exact p (loc w _ (fun i => False.elim (Nat.not_lt_zero _ i.isLt)) h)
  | succ k ih =>
    have branch (b : Bool) :=
      ih (fun w => P (pushBit b w)) (by
        intro x y eq
        apply loc
        intro i
        cases i with
        | mk i h =>
          cases i with
          | zero => rfl
          | succ j => exact eq ⟨j, Nat.lt_of_succ_lt_succ h⟩)
        (fun w => test (pushBit b w))
    cases branch false with
    | inl p =>
      cases p with
      | intro w hw => exact Or.inl ⟨_, hw⟩
    | inr p =>
      cases branch true with
      | inl q =>
        cases q with
        | intro w hw => exact Or.inl ⟨_, hw⟩
      | inr q =>
        apply Or.inr
        intro ex
        cases ex with
        | intro w h =>
          have e := loc w _ (reassemble w) h
          cases hb : w ⟨0, Nat.zero_lt_succ k⟩ with
          | false => rw [hb] at e; exact p ⟨_,e⟩
          | true => rw [hb] at e; exact q ⟨_,e⟩

theorem halfCases (g : CNF n) (z : Word n) :
    Close Half g z ∨ ¬Close Half g z := by
  apply wordCases n (fun w => Sat g w ∧ Half n (ham z w))
  · intro v w eq hv
    have h : ∀ i, i < n → extend n v i = extend n w i := by
      intro i hi
      unfold extend
      rw [dif_pos hi, dif_pos hi]
      exact eq _
    refine ⟨onlyDeclared g _ _ h hv.left, ?_⟩
    unfold ham
    rw [← distanceLocal _ _ _ n h]
    exact hv.right
  · intro w
    unfold Sat Accept Half
    exact Decidable.em _

theorem tallyExists (t : Nat) (E : Bits → Prop) (dec : ∀ u, E u ∨ ¬ E u) :
    ∃ k, Tally t E k := by
  induction t generalizing E with
  | zero =>
    cases dec [] with
    | inl a => exact ⟨1, Or.inl ⟨a,rfl⟩⟩
    | inr a => exact ⟨0, Or.inr ⟨a,rfl⟩⟩
  | succ t ih =>
    cases ih (fun b => E (false :: b)) (fun b => dec (false :: b)) with
    | intro a ha =>
      cases ih (fun b => E (true :: b)) (fun b => dec (true :: b)) with
      | intro b hb => exact ⟨a+b, a,b,ha,hb,rfl⟩

theorem successCount (g : CNF n) (z : Bits → Word n) (t : Nat) :
    ∃ k, Tally t (fun b => Close Half g (z b)) k :=
  tallyExists t _ (fun b => halfCases g (z b))

#print axioms reassemble
#print axioms wordCases
#print axioms halfCases
#print axioms tallyExists
#print axioms successCount
end SatReview

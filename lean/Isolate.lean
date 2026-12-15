import FlipCount
namespace SatReview.Gen.Hist
open Names
theorem isolateAt {f g : Nat → Nat} {i n : Nat} (l : i < n)
    (h : ∀ j, j < n → j ≠ i → f j = g j) :
    ∃ a, sumFirst f n = a+f i ∧ sumFirst g n = a+g i := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero _ l)
  | succ n ih =>
    cases Nat.lt_or_ge i n with
    | inl lt =>
      cases ih lt (fun j hj => h j (Nat.lt_trans hj (Nat.lt_succ_self _))) with
      | intro a u =>
        refine ⟨a+g n,?_,?_⟩
        · rw [sumFirst,u.left,h _ (Nat.lt_succ_self _) (Ne.symm (Nat.ne_of_lt lt)),Nat.add_right_comm]
        · rw [sumFirst,u.right,Nat.add_right_comm]
    | inr v =>
      have e := Nat.le_antisymm (Nat.le_of_lt_succ l) v
      have q := sumCongr f g n (fun j hj => h _ (Nat.lt_trans hj (Nat.lt_succ_self _))
        (Nat.ne_of_lt (Nat.lt_of_lt_of_le hj v)))
      rw [e,sumFirst,sumFirst,q]
      exact ⟨_,rfl,rfl⟩

abbrev Draw := Nat → Nat → Bool
def signOf (u : Draw) : SignTable := fun i t => u t i
def rowSide (w : Coeff) (d : Nat) (u : Draw) (t : Nat) (b : Bool) :=
  projectSide (signOf u) d w t b
def entryPart (w : Coeff) (u : Draw) (i t : Nat) (b : Bool) := w i (b == u t i)
def rowGap (w : Coeff) (d : Nat) (u : Draw) (t : Nat) :=
  projection (signOf u) d w t
def sumEnergy (w : Coeff) (d n : Nat) (u : Draw) := normN n (rowGap w d u)
def massAt (w : Coeff) (i : Nat) := delta (w i true) (w i false)

theorem flippedEntry (w : Coeff) (u : Draw) (i t : Nat) (b : Bool) :
    entryPart w (flipChoice i t u) i t b = entryPart w u i t (!b) := by
  unfold entryPart flipChoice
  rw [editHere,editHere]
  cases u t i <;> cases b <;> rfl

theorem flippedRow (w : Coeff) (u : Draw) {i d : Nat} (h : i < d) (t : Nat) (b : Bool) :
    ∃ a, rowSide w d u t b = a+entryPart w u i t b ∧
      rowSide w d (flipChoice i t u) t b = a+entryPart w u i t (!b) := by
  rw [← flippedEntry]
  apply isolateAt (f:=fun j => entryPart w u j t b)
    (g:=fun j => entryPart w (flipChoice i t u) j t b) h
  intro j _ l
  dsimp only [entryPart,flipChoice]
  rw [editHere,editAway _ _ _ _ l]

theorem flippedEnergy (w : Coeff) (u : Draw) (i d : Nat) {t n : Nat} (h : t < n) :
    ∃ R, sumEnergy w d n u = square (rowGap w d u t)+R ∧
      sumEnergy w d n (flipChoice i t u) = square (rowGap w d (flipChoice i t u) t)+R := by
  have e (j : Nat) (_ : j < n) (l : j ≠ t) :
      square (rowGap w d u j) = square (rowGap w d (flipChoice i t u) j) := by
    have eq (b : Bool) : rowSide w d u j b = rowSide w d (flipChoice i t u) j b := by
      apply sumCongr
      intro k _
      dsimp only [signOf,flipChoice]
      rw [editAway _ _ _ _ l]
    unfold rowGap projection
    exact congrArg square ((congrArg (fun a => delta a (rowSide w d u j false)) (eq true)).trans
      (congrArg (delta (rowSide w d (flipChoice i t u) j true)) (eq false)))
  cases isolateAt (f:=fun j => square (rowGap w d u j))
    (g:=fun j => square (rowGap w d (flipChoice i t u) j)) h e with
  | intro a v => exact ⟨a,v.left.trans (Nat.add_comm _ _),v.right.trans (Nat.add_comm _ _)⟩

#print axioms isolateAt
#print axioms flippedEntry
#print axioms flippedRow
#print axioms flippedEnergy
end SatReview.Gen.Hist

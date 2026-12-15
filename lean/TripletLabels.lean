import TripletMeaning
namespace SatReview.Gen.Hist.VM.Triplet
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
theorem member (xs : List Nat) (j : Nat) (l : j < xs.length) :
    Walsh.readCodes xs j ∈ xs := by
  induction xs with
  | nil => cases l
  | cons x xs ih =>
    rw [Walsh.readCodes]
    cases Nat.lt_or_ge j xs.length with
    | inl h => rw [if_neg (Nat.ne_of_lt h)]; exact .tail _ (ih h)
    | inr h => rw [if_pos (Nat.le_antisymm (Nat.le_of_lt_succ l) h)]; exact .head _
theorem index (xs : List Nat) (x : Nat) (h : x ∈ xs) :
    ∃ j, j < xs.length ∧ Walsh.readCodes xs j = x := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    cases h with
    | head =>
      refine ⟨ys.length,Nat.lt_succ_self _,?_⟩
      rw [Walsh.readCodes,if_pos rfl]
    | tail _ v =>
      cases ih v with
      | intro j p =>
        refine ⟨j,Nat.lt_trans p.left (Nat.lt_succ_self _),?_⟩
        rw [Walsh.readCodes,if_neg (Nat.ne_of_lt p.left),p.right]
theorem label (xs : List Nat) (a : Nat) (h : a ≤ xs.length) :
    Walsh.labelOf (Walsh.readCodes xs) a ∈ 0::xs := by
  cases a with
  | zero => exact .head _
  | succ j => exact .tail _ (member xs j h)
theorem cover (xs : List Nat) (x : Nat) (h : x ∈ 0::xs) :
    ∃ a, a ≤ xs.length ∧ Walsh.labelOf (Walsh.readCodes xs) a = x := by
  cases h with
  | head => exact ⟨0,Nat.zero_le _,rfl⟩
  | tail _ v =>
    cases Triplet.index xs x v with
    | intro j p => exact ⟨j+1,p.left,p.right⟩
theorem zero (f : Nat → Nat) (n : Nat) (h : ∀ i, i < n → f i = 0) :
    sumFirst f n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumFirst,ih (fun i l => h i (Nat.lt_trans l (Nat.lt_succ_self n))),h n (Nat.lt_succ_self n)]
#print axioms member
#print axioms index
#print axioms label
#print axioms cover
#print axioms zero
end SatReview.Gen.Hist.VM.Triplet

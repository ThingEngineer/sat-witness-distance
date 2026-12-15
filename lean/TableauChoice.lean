import TableauRules
namespace SatReview.Gen.Hist.VM.Tableau
open Names Iso
def Track := Nat → Letter → Prop
structure Choices (f : Track) (j n : Nat) : Prop where
  pick : ∀ k, k < n → f (j+k) none ∨ f (j+k) (some false) ∨ f (j+k) (some true)
  stop : ∀ k, k < n → f (j+k) none → f (j+k+1) none

theorem choose {f : Track} {j n : Nat} (h : Choices f j n) :
    ∃ w : Bits, w.length ≤ n ∧ ∀ i, i < n → f (j+i) (w.get? i) := by
  induction n generalizing j with
  | zero => exact ⟨[],Nat.zero_le _,fun i l => False.elim (Nat.not_lt_zero i l)⟩
  | succ n ih =>
    have p : Choices f (j+1) n := by
      constructor
      · intro k l
        rw [Nat.add_right_comm]
        exact h.pick (k+1) (Nat.succ_lt_succ l)
      intro k l
      rw [Nat.add_right_comm j 1 k]
      exact h.stop (k+1) (Nat.succ_lt_succ l)
    cases ih p with
    | intro w e =>
      have a (v : Bool) (u : f j (some v)) :
          ∃ b : Bits, b.length ≤ n+1 ∧ ∀ i, i < n+1 → f (j+i) (b.get? i) := by
        refine ⟨v::w,Nat.succ_le_succ e.left,?_⟩
        intro i l
        cases i with
        | zero => exact u
        | succ i =>
          have b := e.right i (Nat.le_of_succ_le_succ l)
          rw [Nat.add_right_comm] at b
          exact b
      cases h.pick 0 (Nat.succ_pos n) with
      | inl b =>
        refine ⟨[],Nat.zero_le _,?_⟩
        intro i l
        induction i with
        | zero => exact b
        | succ i ih =>
          have z := Nat.lt_trans (Nat.lt_succ_self i) l
          have q : ([] : Bits).get? i = none := outside [] _ (Nat.zero_le _)
          exact h.stop i z (by rw [← q]; exact ih z)
      | inr b =>
        cases b with
        | inl l => exact a false l
        | inr l => exact a true l

theorem prefixAt (x w : Bits) (i : Nat) (l : i < x.length) :
    (x++w).get? i = x.get? i := by
  induction x generalizing i with
  | nil => exact False.elim (Nat.not_lt_zero i l)
  | cons b x ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i (Nat.le_of_succ_le_succ l)

theorem suffixAt (x w : Bits) (i : Nat) : (x++w).get? (x.length+i) = w.get? i := by
  induction x with
  | nil => rw [List.length_nil,Nat.zero_add]; rfl
  | cons b x ih => rw [List.length_cons,Nat.succ_add]; exact ih
#print axioms choose
#print axioms prefixAt
#print axioms suffixAt
end SatReview.Gen.Hist.VM.Tableau

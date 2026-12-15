import Signs
namespace SatReview.Gen.Hist
open Names
variable {n : Nat}
def sparseFrom (j : Nat) (g : CNF n) :=
  ∀ i, degree i g ≤ 1 ∧ (i.val < j → degree i g = 0)

theorem lowZero {i : Fin n} {c : Clause n} (h : ∀ x, x ∈ c → i.val < x.idx.val) :
    containsVar i c = false := by
  induction c with
  | nil => rfl
  | cons a c ih =>
    have e : a.idx ≠ i := fun t => Nat.ne_of_lt (h a (List.Mem.head _)) (congrArg Fin.val t.symm)
    rw [containsVar,misses e,ih (fun x u => h x (List.Mem.tail _ u))]
    rfl

theorem sparseStep {j : Nat} {a b c : Lit n} {g : CNF n}
    (ha : a.idx.val = j) (hb : b.idx.val = j+1) (hc : c.idx.val = j+2)
    (s : sparseFrom (j+3) g) : sparseFrom j ([a,b,c]::g) := by
  intro i
  have t := s i
  rw [degree]
  have little : i.val < j → containsVar i [a,b,c] = false := by
    intro l
    apply lowZero
    intro x h
    cases h with
    | head => rw [ha]; exact l
    | tail _ w =>
      cases w with
      | head => rw [hb]; exact Nat.lt_trans l (Nat.lt_succ_self _)
      | tail _ z =>
        cases z with
        | head => rw [hc]; exact Nat.lt_of_lt_of_le l (Nat.le_add_right _ _)
        | tail _ bad => cases bad
  constructor
  · cases Nat.lt_or_ge i.val (j+3) with
    | inl u =>
      rw [t.right u]
      cases containsVar i [a,b,c] <;> decide
    | inr u =>
      have m : ∀ k : Fin n, k.val < j+3 → (k.val == i.val) = false :=
        fun k l => misses (fun e => Nat.ne_of_lt (Nat.lt_of_lt_of_le l u) (congrArg Fin.val e))
      rw [containsVar,containsVar,containsVar,m _ (by rw [ha]; exact Nat.le_add_right (j+1) 2),
        m _ (by rw [hb]; exact Nat.le_succ _),m _ (by rw [hc]; exact Nat.le_refl _)]
      exact Nat.le_trans (Nat.le_of_eq (Nat.zero_add _)) t.left
  · intro l
    rw [little l,t.right (Nat.lt_of_lt_of_le l (Nat.le_add_right _ 3))]
    rfl

theorem externalSparse (rs : Rows) (j : Nat) (h : j+6*rs.length ≤ n) :
    sparseFrom j (external n rs j h) := by
  induction rs generalizing j with
  | nil => exact fun _ => ⟨Nat.zero_le _, fun _ => rfl⟩
  | cons r rs ih =>
    rw [external]
    apply sparseStep
    · rfl
    · rfl
    · rfl
    apply sparseStep
    · rfl
    · rfl
    · rfl
    exact ih _ _

theorem sixOrSeven (q : Input) (i : Fin (owners q).length) :
    6 ≤ degree i (formula q) ∧ degree i (formula q) ≤ 7 := by
  rw [formula,degreeConcat,(cycleFacts q i).left]
  exact ⟨Nat.le_add_left _ _, Nat.add_le_add_right
    ((externalSparse (record q).rows 0 (fit _ (record q).value) i).left) _⟩
#print axioms lowZero
#print axioms sparseStep
#print axioms externalSparse
#print axioms sixOrSeven
end SatReview.Gen.Hist

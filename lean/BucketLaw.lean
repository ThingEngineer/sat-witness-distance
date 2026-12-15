import CycleLaw
namespace SatReview.Gen
variable {n : Nat}

theorem concatSat (v : Env) (p q : CNF n) :
    Accept (p ++ q) v ↔ Accept p v ∧ Accept q v := by
  have eq : eval v (p ++ q) = (eval v p && eval v q) := by
    induction p with
    | nil => rfl
    | cons c cs ih =>
      rw [List.cons_append,eval,eval,ih]
      cases clauseEval v c <;> cases eval v cs <;> cases eval v q <;> rfl
  unfold Accept
  rw [eq]
  cases eval v p <;> cases eval v q <;> decide

def every (v : Env) (xs : List (Group n)) := ∀ g, g ∈ xs → uniform v g

theorem everyCons (v : Env) (x : Group n) (xs : List (Group n)) :
    every v (x :: xs) ↔ uniform v x ∧ every v xs := by
  constructor
  · intro h
    exact ⟨h _ (List.Mem.head _),fun g hg => h _ (List.Mem.tail _ hg)⟩
  · intro h g hg
    cases hg with
    | head => exact h.left
    | tail _ t => exact h.right _ t

theorem eachGroup (v : Env) (xs : List (Group n)) :
    Accept ((xs.map internal).join) v ↔ every v xs := by
  induction xs with
  | nil =>
    constructor
    · intro _ g hg; cases hg
    · intro _; rfl
  | cons x xs ih =>
    have q := concatSat v (internal x) ((xs.map internal).join)
    have e := everyCons v x xs
    have t := internalExact v x
    exact ⟨fun h => e.mpr ⟨t.mp (q.mp h).left,ih.mp (q.mp h).right⟩,
      fun h => q.mpr ⟨t.mpr (e.mp h).left,ih.mpr (e.mp h).right⟩⟩

abbrev Bins (n : Nat) := Array (Group n)
def collect (a : Bins n) (i : Nat) (h : i ≤ a.size) (tail : List (Group n)) :=
  Id.run (Array.foldrM.fold (m:=Id) List.cons a 0 i h tail)

theorem collectAll (v : Env) (a : Bins n) (i : Nat) (h : i ≤ a.size)
    (tail : List (Group n)) :
    every v (collect a i h tail) ↔
      (∀ j, ∀ hj : j < i, uniform v (a.get ⟨j,Nat.lt_of_lt_of_le hj h⟩)) ∧ every v tail := by
  induction i generalizing tail with
  | zero =>
    constructor
    · intro p; exact ⟨fun j hj => False.elim (Nat.not_lt_zero j hj),p⟩
    · intro p; exact p.right
  | succ i ih =>
    let g := a.get ⟨i,h⟩
    have eq : collect a (i+1) h tail =
        collect a i (Nat.le_of_succ_le h) (g :: tail) := rfl
    rw [eq]
    have t := ih (Nat.le_of_succ_le h) (g :: tail)
    have e := everyCons v g tail
    constructor
    · intro p
      have q := t.mp p
      refine ⟨?_,(e.mp q.right).right⟩
      intro j hj
      cases Nat.lt_or_ge j i with
      | inl lt => exact q.left j lt
      | inr ge =>
        have ji := Nat.le_antisymm (Nat.le_of_lt_succ hj) ge
        cases ji
        exact (e.mp q.right).left
    · intro p
      exact t.mpr ⟨fun j hj => p.left j (Nat.lt_trans hj (Nat.lt_succ_self i)),
          e.mpr ⟨p.left i (Nat.lt_succ_self i),p.right⟩⟩

theorem collectList (a : Bins n) :
    a.toList = collect a a.size (Nat.le_refl _) [] := by
  unfold Array.toList Array.foldr Array.foldrM
  rw [dif_pos (Nat.le_refl a.size)]
  cases Nat.eq_zero_or_pos a.size with
  | inr p => rw [if_pos p]; rfl
  | inl p =>
    have t : ¬ 0 < a.size := by rw [p]; exact Nat.lt_irrefl _
    rw [if_neg t]
    have e (k : Nat) (hk : k ≤ a.size) (u : k = 0) : collect a k hk [] = [] := by
      cases u
      rfl
    exact (e _ _ p).symm

theorem arrayLaw (v : Env) (a : Bins n) :
    every v a.toList ↔ ∀ j, ∀ h : j < a.size, uniform v (a.get ⟨j,h⟩) := by
  rw [collectList]
  have t := collectAll v a a.size (Nat.le_refl _) []
  exact ⟨fun p => (t.mp p).left,fun p => t.mpr ⟨p,by intro g hg; cases hg⟩⟩

#print axioms concatSat
#print axioms everyCons
#print axioms eachGroup
#print axioms collectAll
#print axioms collectList
#print axioms arrayLaw
end SatReview.Gen


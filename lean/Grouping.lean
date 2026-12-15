import BucketLaw
namespace SatReview.Gen
variable {n : Nat}

def bucket (a : Bins n) (j : Nat) : Group n := a.data.getD j []

theorem getAt {α : Type} (xs : List α) (i : Nat) (h : i < xs.length) (d : α) :
    xs.getD i d = xs.get ⟨i,h⟩ := by
  induction xs generalizing i with
  | nil => exact False.elim (Nat.not_lt_zero i h)
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i (Nat.lt_of_succ_lt_succ h)

theorem getFar {α : Type} (xs : List α) (i : Nat) (h : xs.length ≤ i) (d : α) :
    xs.getD i d = d := by
  induction xs generalizing i with
  | nil => cases i <;> rfl
  | cons x xs ih =>
    cases i with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ i => exact ih i (Nat.le_of_succ_le_succ h)

theorem arrayAll (v : Env) (a : Bins n) :
    every v a.toList ↔ ∀ j, uniform v (bucket a j) := by
  apply Iff.trans (arrayLaw v a)
  constructor
  · intro h j
    unfold bucket
    cases Nat.lt_or_ge j a.size with
    | inl lt => rw [getAt a.data j lt]; exact h j lt
    | inr ge => rw [getFar a.data j ge]; intro i hi; cases hi
  · intro h j hj
    have e := h j
    unfold bucket at e
    rw [getAt a.data j hj] at e
    exact e

theorem setLength {α : Type} (xs : List α) (i : Nat) (x : α) :
    (xs.set i x).length = xs.length := by
  induction xs generalizing i with
  | nil => cases i <;> rfl
  | cons y ys ih =>
    cases i with
    | zero => rfl
    | succ i => exact congrArg Nat.succ (ih i)

theorem getSet {α : Type} (xs : List α) (i j : Nat) (x d : α) (hi : i < xs.length) :
    (xs.set i x).getD j d = if i = j then x else xs.getD j d := by
  induction xs generalizing i j with
  | nil => exact False.elim (Nat.not_lt_zero _ hi)
  | cons y ys ih =>
    cases i with
    | zero => cases j <;> rfl
    | succ i =>
      cases j with
      | zero => rfl
      | succ j =>
        have e := ih i j (Nat.lt_of_succ_lt_succ hi)
        cases Decidable.em (i = j) with
        | inl eq => rw [if_pos eq] at e; rw [if_pos (congrArg Nat.succ eq)]; exact e
        | inr neq =>
          rw [if_neg neq] at e
          rw [if_neg (fun h => neq (Nat.succ.inj h))]
          exact e

abbrev Entry (n : Nat) := Wire × Fin n
def place (a : Bins n) (e : Entry n) := a.modify (key e.fst) (fun g => e.snd :: g)
theorem placeSet (a : Bins n) (e : Entry n) (h : key e.fst < a.size) :
    (place a e).data = a.data.set (key e.fst) (e.snd :: bucket a (key e.fst)) := by
  unfold place Array.modify Array.modifyM bucket
  rw [dif_pos h,getAt a.data _ h]
  rfl

def located (es : List (Entry n)) (j : Nat) (i : Fin n) :=
  ∃ e, e ∈ es ∧ key e.fst = j ∧ e.snd = i

theorem placed (a : Bins n) (es : List (Entry n))
    (bound : ∀ e, e ∈ es → key e.fst < a.size) (j : Nat) (i : Fin n) :
    i ∈ bucket (es.foldl place a) j ↔ i ∈ bucket a j ∨ located es j i := by
  induction es generalizing a with
  | nil =>
    constructor
    · intro h; exact Or.inl h
    · intro h
      cases h with
      | inl p => exact p
      | inr p =>
        cases p with
        | intro e he => cases he.left
  | cons e es ih =>
    have ok := bound e (List.Mem.head _)
    have sz : (place a e).size = a.size := by
      unfold Array.size
      rw [placeSet a e ok,setLength]
    have t := ih (place a e) (fun f hf => by rw [sz]; exact bound f (List.Mem.tail _ hf))
    have fg : bucket (place a e) j =
        if key e.fst = j then e.snd :: bucket a j else bucket a j := by
      unfold bucket
      rw [placeSet a e ok,getSet _ _ _ _ _ ok]
      cases Decidable.em (key e.fst = j) with
      | inl p => rw [if_pos p,if_pos p,p]; rfl
      | inr p => rw [if_neg p,if_neg p]
    apply Iff.trans t
    rw [fg]
    constructor
    · intro h
      cases h with
      | inl p =>
        cases Decidable.em (key e.fst = j) with
        | inl u =>
          rw [if_pos u] at p
          cases p with
          | head => exact Or.inr ⟨e,List.Mem.head _,u,rfl⟩
          | tail _ hi => exact Or.inl hi
        | inr u => rw [if_neg u] at p; exact Or.inl p
      | inr p =>
        cases p with
        | intro f hf => exact Or.inr ⟨f,List.Mem.tail _ hf.left,hf.right⟩
    · intro h
      cases h with
      | inl p =>
        apply Or.inl
        cases Decidable.em (key e.fst = j) with
        | inl u => rw [if_pos u]; exact List.Mem.tail _ p
        | inr u => rw [if_neg u]; exact p
      | inr p =>
        cases p with
        | intro f hf =>
          cases hf.left with
          | head =>
            apply Or.inl
            rw [if_pos hf.right.left,← hf.right.right]
            exact List.Mem.head _
          | tail _ hm => exact Or.inr ⟨f,hm,hf.right⟩

#print axioms getAt
#print axioms getFar
#print axioms arrayAll
#print axioms setLength
#print axioms getSet
#print axioms placeSet
#print axioms placed
end SatReview.Gen


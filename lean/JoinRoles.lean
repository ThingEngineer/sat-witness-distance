import Roles
namespace SatReview.Gen.Hist
open Names
variable {n : Nat} {A : Type}
theorem simpleJoin {xs ys : List A} (a : simpleList xs) (b : simpleList ys)
    (c : ∀ i, i ∈ xs → i ∈ ys → False) : simpleList (xs ++ ys) := by
  induction xs with
  | nil => exact b
  | cons x xs ih =>
    rw [List.cons_append]
    refine ⟨?_,ih a.right (fun i h => c i (List.Mem.tail _ h))⟩
    intro h
    cases (onEither _ _ _).mp h with
    | inl l => exact a.left l
    | inr l => exact c x (List.Mem.head _) l

theorem moveOr {a b c d : Prop} (f : a → b) (g : c → d) (h : a ∨ c) : b ∨ d := by
  cases h with
  | inl t => exact Or.inl (f t)
  | inr t => exact Or.inr (g t)

theorem reorderJoin {xs ys us vs : List A} (a : reorders xs us) (b : reorders ys vs)
    (c : ∀ i, i ∈ us → i ∈ vs → False) : reorders (xs ++ ys) (us ++ vs) := by
  refine ⟨simpleJoin a.left b.left (fun i h t => c i ((a.right i).mp h) ((b.right i).mp t)),?_⟩
  intro i
  apply Iff.trans (onEither i xs ys)
  apply Iff.trans _ (onEither i us vs).symm
  exact ⟨moveOr (a.right i).mp (b.right i).mp,moveOr (a.right i).mpr (b.right i).mpr⟩

theorem cycleJoin {g f : CNF n} {xs ys : Group n} (u : cyclesOn g xs) (v : cyclesOn f ys)
    (t : ∀ i, i ∈ xs → i ∈ ys → False) : cyclesOn (g ++ f) (xs ++ ys) := by
  cases u with
  | intro a h =>
    cases h with
    | intro b h =>
      cases h with
      | intro c h =>
        cases v with
        | intro x w =>
          cases w with
          | intro y w =>
            cases w with
            | intro z w =>
              exact ⟨_,_,_,combineRoles h.left w.left,
                reorderJoin h.right.left w.right.left t,
                reorderJoin h.right.right.left w.right.right.left t,
                reorderJoin h.right.right.right w.right.right.right t⟩

theorem emptyRoles : cyclesOn ([] : CNF n) [] := by
  have e : reorders ([] : Group n) [] := ⟨True.intro,fun _ => Iff.rfl⟩
  exact ⟨[],[],[],Paired.nil,e,e,e⟩

theorem groupRoles (q : Input) (j : Nat) :
    let g := bucket (groupArray (owners q)) j
    cyclesOn (internal g) g := by
  dsimp only
  cases e : bucket (groupArray (owners q)) j with
  | nil => exact emptyRoles
  | cons i xs =>
    have hi : i ∈ bucket (groupArray (owners q)) j := by rw [e]; exact List.Mem.head _
    have h := fourEach q i
    rw [(bucketExact _ _ _).mp hi] at h
    rw [← e]
    exact localRoles _ (simpleBucket _ _) h

theorem rolesCollect (q : Input) (k : Nat) (hk : k ≤ (groupArray (owners q)).size)
    (xs : List (Group (owners q).length)) (u : cyclesOn (xs.map internal).join xs.join)
    (f : ∀ i, i ∈ xs.join → k ≤ ownerKey (owners q) i) :
    let a := collect (groupArray (owners q)) k hk xs
    cyclesOn (a.map internal).join a.join := by
  let b := groupArray (owners q)
  induction k generalizing xs with
  | zero => exact u
  | succ k ih =>
    apply ih (Nat.le_of_succ_le hk) (b.get ⟨k,hk⟩ :: xs)
    · have e : bucket b k = b.get ⟨k,hk⟩ := getAt b.data k hk []
      rw [← e,List.map,List.join,List.join]
      apply cycleJoin (groupRoles q k) u
      intro i hi t
      have l := f i t
      rw [(bucketExact _ _ _).mp hi] at l
      exact Nat.not_le_of_gt (Nat.lt_succ_self k) l
    · have e : bucket b k = b.get ⟨k,hk⟩ := getAt b.data k hk []
      rw [← e,List.join]
      intro i hi
      cases (onEither _ _ _).mp hi with
      | inl p => exact Nat.le_of_eq ((bucketExact _ _ _).mp p).symm
      | inr p => exact Nat.le_of_succ_le (f i p)

theorem physicalRoles (q : Input) : cyclesOn (allCycles (owners q)) (buckets (owners q)).join := by
  have e := rolesCollect q _ (Nat.le_refl _) [] emptyRoles (by intro i hi; cases hi)
  dsimp only at e
  rw [← collectList] at e
  exact e
#print axioms simpleJoin
#print axioms moveOr
#print axioms reorderJoin
#print axioms cycleJoin
#print axioms emptyRoles
#print axioms groupRoles
#print axioms rolesCollect
#print axioms physicalRoles
end SatReview.Gen.Hist

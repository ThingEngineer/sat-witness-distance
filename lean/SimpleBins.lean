import ActualContacts
namespace SatReview.Gen.Hist
open Names
variable {n : Nat} {A : Type}

def simpleList : List A → Prop
  | [] => True
  | x::xs => (x ∈ xs → False) ∧ simpleList xs

theorem simpleIndices (k : Nat) (h : k ≤ n) (tail : Group n) (s : simpleList tail)
    (g : ∀ i, i ∈ tail → k ≤ i.val) : simpleList (indices n k h tail) := by
  induction k generalizing tail with
  | zero => exact s
  | succ k ih =>
    apply ih (Nat.le_of_succ_le h) (⟨k,h⟩ :: tail)
    · exact ⟨fun e => Nat.not_le_of_gt (Nat.lt_succ_self k) (g _ e),s⟩
    · intro i hi
      cases hi with
      | head => exact Nat.le_refl _
      | tail _ a => exact Nat.le_of_succ_le (g i a)

theorem simpleFold (xs : Bus) (ys : Group n) (a : Bins n) (j : Nat)
    (h : simpleList ys) (s : simpleList (bucket a j))
    (l : ∀ i, i ∈ ys → i ∈ bucket a j → False)
    (b : ∀ e, e ∈ xs.zip ys → key e.fst < a.size) :
    simpleList (bucket ((xs.zip ys).foldl place a) j) := by
  induction xs generalizing ys a with
  | nil => exact s
  | cons x xs ih =>
    cases ys with
    | nil => exact s
    | cons y ys =>
      let e := (x,y)
      have ok : key e.fst < a.size := b _ (List.Mem.head _)
      have sz : (place a e).size = a.size := by
        unfold Array.size
        rw [placeSet a e ok,setLength]
      have u : bucket (place a e) j =
          if key e.fst = j then y :: bucket a j else bucket a j := by
        unfold bucket
        rw [placeSet a e ok,getSet _ _ _ _ _ ok]
        cases decEq (key e.fst) j with
        | isTrue p => rw [if_pos p,if_pos p,p]; rfl
        | isFalse p => rw [if_neg p,if_neg p]
      apply ih ys (place a e) h.right
      · rw [u]
        cases decEq (key e.fst) j with
        | isTrue p => rw [if_pos p]; exact ⟨l _ (List.Mem.head _),s⟩
        | isFalse p => rw [if_neg p]; exact s
      · intro i hi
        rw [u]
        cases decEq (key e.fst) j with
        | isTrue p =>
          rw [if_pos p]
          intro v
          cases v with
          | head => exact h.left hi
          | tail _ t => exact l i (List.Mem.tail _ hi) t
        | isFalse p => rw [if_neg p]; exact l i (List.Mem.tail _ hi)
      · intro f hf
        rw [sz]
        exact b f (List.Mem.tail _ hf)

theorem simpleBucket (xs : Bus) (j : Nat) : simpleList (bucket (groupArray xs) j) := by
  have h : simpleList (ids xs.length) :=
    simpleIndices _ _ [] True.intro (fun i hi => by cases hi)
  apply simpleFold xs (ids xs.length) (initBins xs) j h
  · rw [initEmpty]; exact True.intro
  · rw [initEmpty]; intro i _ hi; cases hi
  · intro e he
    rw [initLength,← (entryLaw xs e).mp he]
    exact (enoughRoom xs 0).right _ e.snd.isLt

theorem simpleReverse (xs ys : List A) (u : simpleList xs) (v : simpleList ys)
    (t : ∀ x, x ∈ xs → x ∈ ys → False) : simpleList (List.reverseAux xs ys) := by
  induction xs generalizing ys with
  | nil => exact v
  | cons x xs ih =>
    apply ih (x::ys) u.right ⟨t x (List.Mem.head _),v⟩
    intro i hi l
    cases l with
    | head => exact u.left hi
    | tail _ w => exact t i (List.Mem.tail _ hi) w
#print axioms simpleIndices
#print axioms simpleFold
#print axioms simpleBucket
#print axioms simpleReverse
end SatReview.Gen.Hist

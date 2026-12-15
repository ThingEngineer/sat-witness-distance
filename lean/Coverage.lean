import Grouping
namespace SatReview.Gen
variable {n : Nat}

def ids (n : Nat) := indices n n (Nat.le_refl _) []
def entries (xs : Bus) := xs.zip (ids xs.length)
def initBins (xs : Bus) : Bins xs.length := Array.mkArray (room xs) []
def groupArray (xs : Bus) := (entries xs).foldl place (initBins xs)

theorem atEnd (k : Nat) (h : k ≤ n) (tail : Group n) (d : Fin n) (j : Nat) :
    (indices n k h tail).getD (k+j) d = tail.getD j d := by
  induction k generalizing tail j with
  | zero => rw [Nat.zero_add]; rfl
  | succ k ih =>
    rw [Nat.succ_add]
    exact ih (Nat.le_of_succ_le h) (⟨k,h⟩ :: tail) (j+1)

theorem atIndex (k : Nat) (h : k ≤ n) (tail : Group n) (d : Fin n)
    (j : Nat) (hj : j < k) :
    (indices n k h tail).getD j d = ⟨j,Nat.lt_of_lt_of_le hj h⟩ := by
  induction k generalizing tail with
  | zero => exact False.elim (Nat.not_lt_zero _ hj)
  | succ k ih =>
    cases Nat.lt_or_ge j k with
    | inl lt => exact ih (Nat.le_of_succ_le h) (⟨k,h⟩ :: tail) lt
    | inr ge =>
      have eq := Nat.le_antisymm (Nat.le_of_lt_succ hj) ge
      cases eq
      exact atEnd _ (Nat.le_of_succ_le h) (⟨_,h⟩ :: tail) d 0

theorem zipped (xs : Bus) (ys : Group n) (d : Fin n) (e : Entry n)
    (len : xs.length = ys.length) :
    e ∈ xs.zip ys ↔ ∃ j, j < xs.length ∧ xs.getD j R = e.fst ∧ ys.getD j d = e.snd := by
  induction xs generalizing ys with
  | nil =>
    constructor
    · intro h; cases h
    · intro h
      cases h with
      | intro j hj => exact False.elim (Nat.not_lt_zero j hj.left)
  | cons x xs ih =>
    cases ys with
    | nil => cases len
    | cons y ys =>
      have t := ih ys (Nat.succ.inj len)
      constructor
      · intro h
        cases h with
        | head => exact ⟨0,Nat.zero_lt_succ _,rfl,rfl⟩
        | tail _ mh =>
          cases t.mp mh with
          | intro j hj => exact ⟨j+1,Nat.succ_lt_succ hj.left,hj.right⟩
      · intro h
        cases h with
        | intro j hj =>
          cases j with
          | zero =>
            have eq : (x,y) = e := by
              have u : x = e.fst := hj.right.left
              have v : y = e.snd := hj.right.right
              rw [u,v]
            rw [← eq]
            exact List.Mem.head _
          | succ j => exact List.Mem.tail _ (t.mpr ⟨j,Nat.lt_of_succ_lt_succ hj.left,hj.right⟩)

theorem entryLaw (xs : Bus) (e : Entry xs.length) :
    e ∈ entries xs ↔ xs.getD e.snd.val R = e.fst := by
  have len : xs.length = (ids xs.length).length := (indicesLength _ (Nat.le_refl _) []).symm
  have t := zipped xs (ids xs.length) e.snd e len
  constructor
  · intro h
    cases t.mp h with
    | intro j hj =>
      have eq := hj.right.right
      have p := atIndex _ (Nat.le_refl xs.length) [] e.snd j hj.left
      have s : j = e.snd.val := congrArg Fin.val (p.symm.trans eq)
      rw [← s]
      exact hj.right.left
  · intro h
    exact t.mpr ⟨_,e.snd.isLt,h,atIndex _ (Nat.le_refl _) [] _ _ e.snd.isLt⟩

theorem maxBoth (a b : Nat) : a ≤ Nat.max a b ∧ b ≤ Nat.max a b := by
  have e : Nat.max a b = if a ≤ b then b else a := rfl
  rw [e]
  cases Nat.le_total a b with
  | inl h => rw [if_pos h]; exact ⟨h,Nat.le_refl _⟩
  | inr h =>
    cases Decidable.em (a ≤ b) with
    | inl p => rw [if_pos p]; exact ⟨p,Nat.le_refl _⟩
    | inr p => rw [if_neg p]; exact ⟨Nat.le_refl _,h⟩

theorem enoughRoom (xs : Bus) (v : Nat) :
    let endSize := xs.foldl (fun k x => Nat.max k (key x+1)) v
    v ≤ endSize ∧ ∀ j, j < xs.length → key (xs.getD j R) < endSize := by
  induction xs generalizing v with
  | nil => exact ⟨Nat.le_refl _,fun j hj => False.elim (Nat.not_lt_zero j hj)⟩
  | cons x xs ih =>
    have p := maxBoth v (key x+1)
    have q := ih (Nat.max v (key x+1))
    refine ⟨Nat.le_trans p.left q.left,?_⟩
    intro j hj
    cases j with
    | zero => exact Nat.le_trans p.right q.left
    | succ j => exact q.right j (Nat.lt_of_succ_lt_succ hj)

theorem initLength (xs : Bus) : (initBins xs).size = room xs := by
  have h (k : Nat) : (List.replicate k ([] : Group xs.length)).length = k := by
    induction k with
    | zero => rfl
    | succ k ih => exact congrArg Nat.succ ih
  exact h _

theorem initEmpty (xs : Bus) (j : Nat) : bucket (initBins xs) j = [] := by
  have h (k j : Nat) : (List.replicate k ([] : Group xs.length)).getD j [] = [] := by
    induction k generalizing j with
    | zero => cases j <;> rfl
    | succ k ih =>
      cases j with
      | zero => rfl
      | succ j => exact ih j
  exact h _ _

def ownerKey (xs : Bus) (i : Fin xs.length) := key (xs.getD i.val R)
theorem bucketExact (xs : Bus) (j : Nat) (i : Fin xs.length) :
    i ∈ bucket (groupArray xs) j ↔ ownerKey xs i = j := by
  have cap : ∀ e, e ∈ entries xs → key e.fst < (initBins xs).size := by
    intro e he
    rw [initLength,← (entryLaw xs e).mp he]
    exact (enoughRoom xs 0).right _ e.snd.isLt
  have t := placed (initBins xs) (entries xs) cap j i
  constructor
  · intro h
    cases t.mp h with
    | inl p => rw [initEmpty] at p; cases p
    | inr p =>
      cases p with
      | intro e he =>
        unfold ownerKey
        rw [← he.right.right,(entryLaw xs e).mp he.left]
        exact he.right.left
  · intro h
    exact t.mpr (Or.inr ⟨(xs.getD i.val R,i),(entryLaw xs _).mpr rfl,h,rfl⟩)

#print axioms atEnd
#print axioms atIndex
#print axioms zipped
#print axioms entryLaw
#print axioms maxBoth
#print axioms enoughRoom
#print axioms initLength
#print axioms initEmpty
#print axioms bucketExact
end SatReview.Gen


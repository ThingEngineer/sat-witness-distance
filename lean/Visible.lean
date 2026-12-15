import ScoringDet
namespace SatReview.Gen.Hist
open Names
-- Reverse the ownership implication for the actual rank bus. Each of
-- its inputs, including the anchor, occurs in an incidence row.
def equalAt (a b : Env) : Zone := fun k _ => a k = b k

theorem everyOfIndex {α : Type} {f : α → Prop} (xs : List α) (d : α)
    (h : ∀ i, i < xs.length → f (xs.getD i d)) : Every f xs := by
  induction xs with
  | nil => exact True.intro
  | cons x xs ih =>
    exact ⟨h 0 (Nat.zero_lt_succ _),ih (fun i hi => h (i+1) (Nat.succ_lt_succ hi))⟩

theorem unSlots {S : Zone} (rs : Rows) (xs : Bus) (h : sees S (slots rs xs)) : sees S rs := by
  induction rs with
  | nil => exact True.intro
  | cons c cs ih =>
    exact ⟨⟨h.left,h.right.left,h.right.right.left⟩,ih h.right.right.right.right.right.right⟩

theorem unAppend {S : Zone} (xs ys : Rows) (h : sees S (xs ++ ys)) :
    sees S xs ∧ sees S ys := by
  induction xs with
  | nil => exact ⟨True.intro,h⟩
  | cons x xs ih =>
    have p := ih h.right
    exact ⟨⟨h.left,p.left⟩,p.right⟩

theorem firstRows {α β : Type} {k l : Nat} {S : Zone} (i : Nat)
    (p : Build α k) (f : α → Build β l) (h : sees S (seqB p f i).rows) :
    sees S (p i).rows := (unAppend (p i).rows (f (p i).value (p i).next).rows h).left

theorem rankVisible (d : Input) (a b : Env) (h : ∀ i, encoded d a i = encoded d b i) :
    readRank a d.extra = readRank b d.extra := by
  let S := equalAt a b
  have all : sees S (owners d) :=
    everyOfIndex (f:=sees S) (owners d) R (fun j hj => h ⟨j,hj⟩)
  have rows : sees S (record d).rows := unSlots (record d).rows _ all
  have alloc : sees S (allocate d.extra 1).rows := by
    unfold record compile at rows
    exact firstRows _ _ _ rows
  have inc (e : Nat) (g : sees S (allocBits e).rows) (i : Nat) (hi : i < e) :
      a (i+1) = b (i+1) := by
    induction e with
    | zero => exact False.elim (Nat.not_lt_zero _ hi)
    | succ e ih =>
      let u := allocBits e
      have t := unAppend (S:=S) u.rows ((label u.next).rows ++ []) g
      cases Nat.lt_or_ge i e with
      | inl lt => exact ih t.left lt
      | inr ge =>
        have x : a u.next = b u.next := t.right.left.left
        have eq : u.next = i+1 := (bitsInfo e a).left.trans
          (congrArg Nat.succ (Nat.le_antisymm ge (Nat.le_of_lt_succ hi)))
        rw [eq] at x
        exact x
  let s := allocBits d.extra
  have p := unAppend (S:=S) s.rows
    ((label s.next).rows ++ ((label (s.next+1)).rows ++ [])) alloc
  apply digitsInject _ _ (d.extra+1)
  · intro k hk
    rw [← rankDigits a _ _ hk,← rankDigits b _ _ hk]
    cases k with
    | zero => exact p.right.left.right.right
    | succ k => exact inc _ p.left k (Nat.lt_of_succ_lt_succ hk)
  · rw [shiftSmall _ _ (rankBound _ _),shiftSmall _ _ (rankBound _ _)]
#print axioms everyOfIndex
#print axioms unSlots
#print axioms unAppend
#print axioms firstRows
#print axioms rankVisible
end SatReview.Gen.Hist

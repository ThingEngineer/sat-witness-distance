import ConnectedQuery
namespace SatReview.Gen.Hist
open Names
variable {α β : Type} {k l : Nat}

def anchorSeed (i : Nat) (rs : Rows) := ∃ w : Wire, w.id = i ∧
  4 ≤ bill (byKey (key w)) rs ∧ ∃ c, c ∈ rs ∧ contact (key w) c

def rooted (p : Build α k) :=
  ∀ i j, i ≤ j → j < (p i).next → anchorSeed j (p i).rows

theorem seedLeft {i : Nat} {xs : Rows} (ys : Rows) (s : anchorSeed i xs) :
    anchorSeed i (xs ++ ys) := by
  cases s with
  | intro w u =>
    cases u.right.right with
    | intro c t =>
      refine ⟨w,u.left,?_,c,(onEither c _ _).mpr (Or.inl t.left),t.right⟩
      rw [billJoin]
      exact Nat.le_trans u.right.left (Nat.le_add_right _ _)

theorem seedRight {i : Nat} {ys : Rows} (xs : Rows) (s : anchorSeed i ys) :
    anchorSeed i (xs ++ ys) := by
  cases s with
  | intro w u =>
    cases u.right.right with
    | intro c t =>
      refine ⟨w,u.left,?_,c,(onEither c _ _).mpr (Or.inr t.left),t.right⟩
      rw [billJoin]
      exact Nat.le_trans u.right.left (Nat.le_add_left _ _)

theorem rootSeq {p : Build α k} {f : α → Build β l}
    (a : rooted p) (b : ∀ x, rooted (f x)) : rooted (seqB p f) := by
  intro i j le lt
  cases Nat.lt_or_ge j (p i).next with
  | inl u => exact seedLeft _ (a i j le u)
  | inr u => exact seedRight _ (b (p i).value _ j u lt)

theorem rootReset {p : Build α k} {e : k = l} (a : rooted p) : rooted (resetCost p e) := a
theorem rootAfter {p : Build α 0} {f : α → Build β l}
    (a : rooted p) (b : ∀ x, rooted (f x)) : rooted (after p f) := rootSeq a b
theorem rootStatic {p : Build α k} (a : ∀ i, (p i).next = i) : rooted p := by
  intro i j le lt
  rw [a] at lt
  exact False.elim (Nat.not_le_of_gt lt le)

theorem rootDone (x : α) : rooted (done x) := rootStatic (fun _ => rfl)

theorem rootSteps {f : Nat → α → Build α k} {a : α} {n : Nat}
    (u : ∀ j x, rooted (f j x)) : rooted (steps f a n) := by
  induction n with
  | zero => exact rootDone _
  | succ n ih => exact rootSeq ih (u n)

theorem rootEach {f : α → Build β 0} {xs : List α}
    (u : ∀ x, rooted (f x)) : rooted (eachA f xs) := by
  induction xs with
  | nil => exact rootDone _
  | cons x xs ih => exact rootSeq (u x) (fun _ => rootSeq ih (fun _ => rootDone _))

theorem rootFor {xs : List α} {f : α → Build Unit 0}
    (u : ∀ x, rooted (f x)) : rooted (forA xs f) :=
  rootSeq (rootEach u) (fun _ => rootDone _)

theorem directSeed (x : Wire) : anchorSeed x.id [⟨x,neg x,R⟩] := by
  refine ⟨x,rfl,?_,_,List.Mem.head _,Or.inl rfl,Or.inr (Or.inr rfl)⟩
  rw [billStep]
  have e : byKey (key x) x = 1 := yesHit _
  have t : byKey (key x) (neg x) = 1 := yesHit _
  have v := Nat.add_le_add (Nat.le_of_eq e.symm) (Nat.le_of_eq t.symm)
  exact Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.le_trans v (Nat.le_add_right _ _))) (Nat.le_add_right _ _)

theorem rootLabel : rooted label := by
  intro i j le lt
  cases Nat.le_antisymm le (Nat.le_of_lt_succ lt)
  exact directSeed (plain i)

theorem rootSpecial : rooted special := by
  intro i j le lt
  cases Nat.le_antisymm le (Nat.le_of_lt_succ lt)
  exact directSeed (liftA (aux i))
#print axioms seedLeft
#print axioms seedRight
#print axioms rootSeq
#print axioms rootReset
#print axioms rootAfter
#print axioms rootStatic
#print axioms rootDone
#print axioms rootSteps
#print axioms rootEach
#print axioms rootFor
#print axioms directSeed
#print axioms rootLabel
#print axioms rootSpecial
end SatReview.Gen.Hist

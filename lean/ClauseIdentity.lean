import Occurrence
namespace SatReview.Gen.Hist
open Names
variable {n : Nat} {g f : CNF n} {x y : Clause n}

def uniqueRows : CNF n → Prop
  | [] => True
  | c::cs => (∀ b, b ∈ cs → SameSigned c b → False) ∧ uniqueRows cs

theorem flipSame (h : SameSigned x y) : SameSigned y x := fun l => (h l).symm

theorem indexUnique (h : uniqueRows g) (i j : Fin g.length)
    (e : SameSigned (g.get i) (g.get j)) : i = j := by
  induction g with
  | nil => exact False.elim (Nat.not_lt_zero i.val i.isLt)
  | cons a xs ih =>
    cases i with
    | mk i u =>
      cases j with
      | mk j v =>
        cases i with
        | zero =>
          cases j with
          | zero => rfl
          | succ j => exact False.elim (h.left _ (atMember xs ⟨j,Nat.lt_of_succ_lt_succ v⟩) e)
        | succ i =>
          cases j with
          | zero => exact False.elim (h.left _ (atMember xs ⟨i,Nat.lt_of_succ_lt_succ u⟩) (flipSame e))
          | succ j =>
            have t := ih h.right ⟨i,Nat.lt_of_succ_lt_succ u⟩ ⟨j,Nat.lt_of_succ_lt_succ v⟩ e
            exact indexEq _ _ (congrArg Nat.succ (congrArg Fin.val t))

theorem rowsCombined (a : uniqueRows g) (b : uniqueRows f)
    (h : ∀ c, c ∈ g → ∀ l, l ∈ f → SameSigned c l → False) : uniqueRows (g ++ f) := by
  induction g with
  | nil => exact b
  | cons c cs ih =>
    rw [List.cons_append]
    refine ⟨?_,ih a.right (fun x hx => h x (List.Mem.tail _ hx))⟩
    intro l hl
    cases (onEither l cs f).mp hl with
    | inl p => exact a.left l p
    | inr p => exact h c (List.Mem.head _) l p

theorem hasIndex {i : Fin n} {c : Clause n} {s : Bool} (h : Lit.mk i s ∈ c) :
    containsVar i c = true := by
  induction c with
  | nil => cases h
  | cons a c ih =>
    cases h with
    | head => rw [containsVar,hitSelf]; rfl
    | tail _ t => rw [containsVar,ih t]; cases (a.idx.val == i.val) <;> rfl

theorem appearsOnce {i : Fin n} {c : Clause n} (hc : c ∈ g)
    (t : containsVar i c = true) : 1 ≤ degree i g := by
  induction g with
  | nil => cases hc
  | cons a as ih =>
    rw [degree]
    cases hc with
    | head => rw [t]; exact Nat.le_add_right _ _
    | tail _ e => exact Nat.le_trans (ih e) (Nat.le_add_left _ _)

theorem noRepeats (t : trueTriples g) (s : ∀ i, degree i g ≤ 1) : uniqueRows g := by
  induction g with
  | nil => exact True.intro
  | cons a as ih =>
    refine ⟨?_,ih (fun c h => t c (List.Mem.tail _ h))
      (fun i => Nat.le_trans (Nat.le_add_left _ _) (s i))⟩
    intro b hb e
    cases liveNeighbor none (t a (List.Mem.head _)) with
    | intro i u =>
      cases u.left with
      | intro l p =>
        have v := (e l).mp p.left
        have k := s l.idx
        rw [degree,hasIndex (i:=l.idx) (s:=l.sign) p.left] at k
        exact Nat.not_le_of_gt (show 1 < 2 from by decide)
          (Nat.le_trans (Nat.add_le_add_left (appearsOnce hb
            (hasIndex (i:=l.idx) (s:=l.sign) v)) 1) k)

theorem uniqueExternal (rs : Rows) (j : Nat) (h : j+6*rs.length ≤ n) :
    uniqueRows (external n rs j h) :=
  noRepeats (freshExternal rs j h) (fun i => (externalSparse rs j h i).left)
#print axioms flipSame
#print axioms indexUnique
#print axioms rowsCombined
#print axioms hasIndex
#print axioms appearsOnce
#print axioms noRepeats
#print axioms uniqueExternal
end SatReview.Gen.Hist

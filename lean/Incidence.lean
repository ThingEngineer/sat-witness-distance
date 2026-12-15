import Traffic
namespace SatReview.Gen.Hist
open Names
variable {n : Nat} {g : CNF n} {d : Option (Fin n)} {A : Type}
def present (d : Option (Fin n)) (i : Fin n) := d ≠ some i
def respects (d : Option (Fin n)) (P : Fin n → Prop) (f : CNF n) :=
  ∀ c, c ∈ f → ∀ i j, Uses i c → Uses j c → present d i → present d j → P i → P j

theorem atMember (xs : List A) (i : Fin xs.length) : xs.get i ∈ xs := by
  induction xs with
  | nil => exact False.elim (Nat.not_lt_zero i.val i.isLt)
  | cons x xs ih =>
    cases i with
    | mk i h =>
      cases i with
      | zero => exact List.Mem.head _
      | succ i => exact List.Mem.tail _ (ih ⟨i,Nat.lt_of_succ_lt_succ h⟩)

theorem memberAt (xs : List A) (x : A) (h : x ∈ xs) : ∃ i, xs.get i = x := by
  induction xs with
  | nil => cases h
  | cons a xs ih =>
    cases h with
    | head => exact ⟨⟨0,Nat.zero_lt_succ _⟩,rfl⟩
    | tail _ t =>
      cases ih t with
      | intro i e => exact ⟨⟨i.val+1,Nat.succ_lt_succ i.isLt⟩,e⟩

theorem atMostOne (d : Option (Fin n)) (i j : Fin n) (h : i ≠ j) :
    present d i ∨ present d j := by
  cases d with
  | none => exact Or.inl (fun a => by cases a)
  | some k =>
    cases decEq k i with
    | isTrue e => exact Or.inr (fun b => h (e.symm.trans (Option.some.inj b)))
    | isFalse f => exact Or.inl (fun a => f (Option.some.inj a))

theorem liveNeighbor (d : Option (Fin n)) {c : Clause n} (h : Triple c) :
    ∃ i, Uses i c ∧ present d i := by
  cases h with
  | intro x u =>
    cases u with
    | intro y v =>
      cases v with
      | intro z w =>
        rw [w.left]
        cases atMostOne d x.idx y.idx w.right.left with
        | inl e => exact ⟨_,⟨x,List.Mem.head _,rfl⟩,e⟩
        | inr e => exact ⟨_,⟨y,List.Mem.tail _ (List.Mem.head _),rfl⟩,e⟩

theorem walkRespects (x : Vertex g) (d : Option (Fin n)) :
    respects d (fun i => Walk g d x (.inl i)) g := by
  intro c hc i j u v _ l p
  cases memberAt g c hc with
  | intro k e =>
    rw [← e] at u v
    exact Walk.step (Walk.step (z := .inr k) p u True.intro) v l

def oneComponent (d : Option (Fin n)) (g : CNF n) :=
  ∀ P, respects d P g → ∀ i j, present d i → present d j → P i → P j

theorem fromVariables (t : ∀ c, c ∈ g → Triple c) (h : oneComponent d g) :
    Connected g d := by
  intro x y hx hy
  have u : ∃ i, present d i ∧ Walk g d x (.inl i) := by
    cases x with
    | inl i => exact ⟨i,hx,Walk.start hx⟩
    | inr k =>
      cases liveNeighbor d (t _ (atMember g k)) with
      | intro i a => exact ⟨i,a.right,Walk.step (Walk.start hx) a.left a.right⟩
  cases u with
  | intro i a =>
    have all := fun j l => h _ (walkRespects x d) i j a.left l a.right
    cases y with
    | inl j => exact all j hy
    | inr k =>
      cases liveNeighbor d (t _ (atMember g k)) with
      | intro j b => exact Walk.step (all j b.right) b.left hy
#print axioms atMember
#print axioms memberAt
#print axioms atMostOne
#print axioms liveNeighbor
#print axioms walkRespects
#print axioms fromVariables
end SatReview.Gen.Hist

import Incidence
namespace SatReview.Gen.Hist
open Names
variable {n : Nat} {d : Option (Fin n)} {P : Fin n → Prop} {α : Type}

def inside (a b : List α) := ∀ x, x ∈ a → x ∈ b
def shaped (d : Option (Fin n)) (P : Fin n → Prop) (g : CNF n) :=
  (∀ c, c ∈ g → Triple c) ∧ respects d P g

theorem shaped.sub {g f : CNF n} (h : shaped d P g) (l : inside f g) :
    shaped d P f :=
  ⟨fun c hc => h.left c (l c hc),fun c hc => h.right c (l c hc)⟩

theorem onEither (x : α) (xs ys : List α) :
    x ∈ xs ++ ys ↔ x ∈ xs ∨ x ∈ ys := by
  induction xs with
  | nil =>
    exact ⟨fun h => Or.inr h,fun h => by cases h with
      | inl p => cases p
      | inr p => exact p⟩
  | cons a xs ih =>
    constructor
    · intro h
      cases h with
      | head => exact Or.inl (List.Mem.head _)
      | tail _ h =>
        cases ih.mp h with
        | inl p => exact Or.inl (List.Mem.tail _ p)
        | inr p => exact Or.inr p
    · intro h
      cases h with
      | inr p => exact List.Mem.tail _ (ih.mpr (Or.inr p))
      | inl p =>
        cases p with
        | head => exact List.Mem.head _
        | tail _ p => exact List.Mem.tail _ (ih.mpr (Or.inl p))

def linked (d : Option (Fin n)) (P : Fin n → Prop) (xs : Group n) :=
  ∀ i, i ∈ xs → ∀ j, j ∈ xs → present d i → present d j → (P i ↔ P j)

theorem tripleFront {a b c : Lit n} (e : Triple [a,b,c]) :
    a.idx ≠ b.idx ∧ a.idx ≠ c.idx ∧ b.idx ≠ c.idx := by
  cases e with
  | intro x u =>
    cases u with
    | intro y v =>
      cases v with
      | intro z w =>
        have l := w.left
        cases l
        exact w.right

theorem clauseLinks {g : CNF n} {a b c : Lit n} (e : shaped d P g)
    (t : [a,b,c] ∈ g) : linked d P [a.idx,b.idx,c.idx] := by
  have u : ∀ i, i ∈ [a.idx,b.idx,c.idx] → Uses i [a,b,c] := by
    intro i h
    cases h with
    | head => exact ⟨a,List.Mem.head _,rfl⟩
    | tail _ v =>
      cases v with
      | head => exact ⟨b,List.Mem.tail _ (List.Mem.head _),rfl⟩
      | tail _ w =>
        cases w with
        | head => exact ⟨c,List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)),rfl⟩
        | tail _ f => cases f
  intro i hi j hj pi pj
  exact ⟨e.right _ t i j (u i hi) (u j hj) pi pj,e.right _ t j i (u j hj) (u i hi) pj pi⟩

theorem extendLinks {a b c : Fin n} {xs : Group n} (f : linked d P [a,b,c])
    (g : linked d P (b::c::xs)) (ne : b ≠ c) : linked d P (a::b::c::xs) := by
  have h : ∃ i, i ∈ [a,b,c] ∧ i ∈ b::c::xs ∧ present d i := by
    cases atMostOne d b c ne with
    | inl l => exact ⟨b,List.Mem.tail _ (List.Mem.head _),List.Mem.head _,l⟩
    | inr l => exact ⟨c,List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)),
        List.Mem.tail _ (List.Mem.head _),l⟩
  cases h with
  | intro k v =>
    have z : ∀ i, i ∈ a::b::c::xs → present d i → (P i ↔ P k) := by
      intro i hi l
      cases hi with
      | head => exact f _ (List.Mem.head _) _ v.left l v.right.right
      | tail _ t => exact g _ t _ v.right.left l v.right.right
    intro i hi j hj pi pj
    exact Iff.trans (z i hi pi) (z j hj pj).symm
#print axioms shaped.sub
#print axioms onEither
#print axioms tripleFront
#print axioms clauseLinks
#print axioms extendLinks
end SatReview.Gen.Hist

import ClauseIdentity
namespace SatReview.Gen.Hist
open Names
variable {n : Nat} {a b c x y z i : Fin n}

theorem onlyNegative (h : Lit.mk i false ∈ arc a b c true) : i = a := by
  cases h with
  | head => rfl
  | tail _ p =>
    cases p with
    | tail _ t =>
      cases t with
      | tail _ w => cases w

theorem onlyPositive (h : Lit.mk i true ∈ arc a b c false) : i = b := by
  cases h with
  | tail _ p =>
    cases p with
    | head => rfl
    | tail _ t =>
      cases t with
      | tail _ w => cases w

theorem oppositeThird (u : b ≠ c) (h : SameSigned (arc a b c true) (arc x y z false)) :
    False := by
  have l := onlyPositive ((h ⟨b,true⟩).mp (List.Mem.tail _ (List.Mem.head _)))
  have r := onlyPositive ((h ⟨c,true⟩).mp (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
  exact u (l.trans r.symm)

theorem arcPositions {g : CNF n} {xs ys zs : Group n} (p : Paired n g xs ys zs)
    {l : Clause n} (e : l ∈ g) :
    ∃ u v w s, l = arc u v w s ∧ u ∈ xs ∧ v ∈ ys ∧ w ∈ zs := by
  induction p with
  | nil => cases e
  | add a b c _ ih =>
    cases e with
    | head => exact ⟨a,b,c,true,rfl,List.Mem.head _,List.Mem.head _,List.Mem.head _⟩
    | tail _ e =>
      cases e with
      | head => exact ⟨a,b,c,false,rfl,List.Mem.head _,List.Mem.head _,List.Mem.head _⟩
      | tail _ t =>
        cases ih t with
        | intro u h =>
          cases h with
          | intro v h =>
            cases h with
            | intro w h =>
              cases h with
              | intro s h =>
                exact ⟨u,v,w,s,h.left,List.Mem.tail _ h.right.left,
                  List.Mem.tail _ h.right.right.left,List.Mem.tail _ h.right.right.right⟩

theorem notInRest {g : CNF n} {xs ys zs : Group n} (p : Paired n g xs ys zs)
    (t : trueTriples g) (u : a ∈ xs → False) (v : b ∈ ys → False) (l : b ≠ c)
    (s : Bool) (r : Clause n) (h : r ∈ g) (e : SameSigned (arc a b c s) r) : False := by
  cases arcPositions p h with
  | intro x f =>
    cases f with
    | intro y f =>
      cases f with
      | intro z f =>
        cases f with
        | intro q f =>
          rw [f.left] at e
          cases s with
          | true =>
            cases q with
            | false => exact oppositeThird l e
            | true =>
              have k := onlyNegative ((e ⟨a,false⟩).mp (List.Mem.head _))
              exact u (by rw [k]; exact f.right.left)
          | false =>
            cases q with
            | true =>
              have m := t _ h
              rw [f.left] at m
              exact oppositeThird (tripleFront m).right.right (flipSame e)
            | false =>
              have k := onlyPositive ((e ⟨b,true⟩).mp (List.Mem.tail _ (List.Mem.head _)))
              exact v (by rw [k]; exact f.right.right.left)

theorem uniqueArcs {g : CNF n} {xs ys zs : Group n} (p : Paired n g xs ys zs)
    (t : trueTriples g) (u : simpleList xs) (v : simpleList ys) : uniqueRows g := by
  induction p with
  | nil => exact True.intro
  | @add g xs ys zs a b c h ih =>
    have z : b ≠ c := (tripleFront (t _ (List.Mem.head _))).right.right
    have f : trueTriples g := fun r e => t r (List.Mem.tail _ (List.Mem.tail _ e))
    refine ⟨?_,notInRest h f u.left v.left z false,ih f u.right v.right⟩
    intro r e
    cases e with
    | head => exact oppositeThird z
    | tail _ l => exact notInRest h f u.left v.left z true _ l

theorem uniqueInternal (q : Input) : uniqueRows (allCycles (owners q)) := by
  cases physicalRoles q with
  | intro x t =>
    cases t with
    | intro y t =>
      cases t with
      | intro z t => exact uniqueArcs t.left (internalTriples q) t.right.left.left t.right.right.left.left
#print axioms onlyNegative
#print axioms onlyPositive
#print axioms oppositeThird
#print axioms arcPositions
#print axioms notInRest
#print axioms uniqueArcs
#print axioms uniqueInternal
end SatReview.Gen.Hist

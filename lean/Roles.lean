import IncidenceProof
namespace SatReview.Gen.Hist
open Names
variable {n : Nat} {A : Type}
def arc (a b c : Fin n) (s : Bool) : Clause n := [⟨a,false⟩,⟨b,true⟩,⟨c,s⟩]

inductive Paired (n : Nat) : CNF n → Group n → Group n → Group n → Prop where
  | nil : Paired n [] [] [] []
  | add {g : CNF n} {xs ys zs : Group n} (a b c : Fin n) : Paired n g xs ys zs →
      Paired n (arc a b c true :: arc a b c false :: g) (a::xs) (b::ys) (c::zs)

theorem combineRoles {g f : CNF n} {xs ys zs us vs ws : Group n}
    (p : Paired n g xs ys zs) (q : Paired n f us vs ws) :
    Paired n (g ++ f) (xs ++ us) (ys ++ vs) (zs ++ ws) := by
  induction p with
  | nil => exact q
  | add a b c _ ih => exact Paired.add a b c ih

theorem circleRoles (a b u v : Fin n) (xs : Group n) :
    Paired n (circle a b (xs ++ [u,v])) (a::b::xs) (b::(xs ++ [u])) (xs ++ [u,v]) := by
  induction xs generalizing a b with
  | nil => exact Paired.add a b u (Paired.add b u v Paired.nil)
  | cons c xs ih => exact Paired.add a b c (ih b c)

def sameItems (xs ys : List A) := ∀ i, i ∈ xs ↔ i ∈ ys

theorem rotateItems (x : A) (xs : List A) : sameItems (xs ++ [x]) (x::xs) := by
  intro i
  constructor
  · intro t
    cases (onEither i xs [x]).mp t with
    | inl l => exact List.Mem.tail _ l
    | inr l =>
      cases l with
      | head => exact List.Mem.head _
      | tail _ e => cases e
  · intro t
    apply (onEither _ _ _).mpr
    cases t with
    | head => exact Or.inr (List.Mem.head _)
    | tail _ e => exact Or.inl e

theorem doubleItems (x y : A) (xs : List A) : sameItems (xs ++ [x,y]) (x::y::xs) := by
  have e : (xs ++ [x]) ++ [y] = xs ++ [x,y] := by
    induction xs with
    | nil => rfl
    | cons a rest ih => rw [List.cons_append,List.cons_append,List.cons_append,ih]
  rw [← e]
  exact fun i => Iff.trans (rotateItems y _ i) (rotateItems x (y::xs) i)

def reorders (xs ys : List A) := simpleList xs ∧ sameItems xs ys

def cyclesOn (g : CNF n) (u : Group n) := ∃ xs ys zs, Paired n g xs ys zs ∧
  reorders xs u ∧ reorders ys u ∧ reorders zs u

theorem localRoles (xs : Group n) (s : simpleList xs) (l : 4 ≤ xs.length) :
    cyclesOn (internal xs) xs := by
  have v : simpleList xs.reverse :=
    simpleReverse xs [] s True.intro (fun _ _ h => by cases h)
  have r : sameItems xs.reverse xs := fun i => reverseLists i xs
  have len : xs.reverse.length = xs.length := flippedLength xs []
  rw [← len] at l
  unfold internal
  cases e : xs.reverse with
  | nil => rw [e] at l; cases l
  | cons a ys =>
    rw [e] at v l r
    cases ys with
    | nil => exact False.elim (Nat.not_le_of_gt (by decide : 1 < 4) l)
    | cons b zs =>
      exact ⟨_,_,_,circleRoles a b a b zs,⟨v,r⟩,
        ⟨rotateSimple v,fun i => Iff.trans (rotateItems a (b::zs) i) (r i)⟩,
        ⟨rotateTwice v,fun i => Iff.trans (doubleItems a b zs i) (r i)⟩⟩
#print axioms combineRoles
#print axioms circleRoles
#print axioms rotateItems
#print axioms doubleItems
#print axioms localRoles
end SatReview.Gen.Hist

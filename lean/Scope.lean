import LookupBudget
import PhysicalWitness
namespace SatReview.Gen.Names
abbrev Zone := Nat → Bool → Prop
def Under (P : Zone) (i : Nat) : Zone := fun k t => k < i ∧ P k t
def Sub (P Q : Zone) := ∀ k t, P k t → Q k t

def Every {α : Type} (f : α → Prop) : List α → Prop
  | [] => True
  | x :: xs => f x ∧ Every f xs

variable {α β : Type} {P Q : Zone} {i j : Nat}

theorem everyMap {f : α → Prop} {g : β → Prop} {xs : List α}
    (h : Every f xs) (u : α → β) (e : ∀ a, f a → g (u a)) :
    Every g (xs.map u) := by
  induction xs with
  | nil => exact True.intro
  | cons a xs ih => exact ⟨e a h.left,ih h.right⟩

theorem everyMove {f g : α → Prop} {xs : List α} (h : Every f xs)
    (e : ∀ a, f a → g a) : Every g xs := by
  induction xs with
  | nil => exact True.intro
  | cons a xs ih => exact ⟨e a h.left,ih h.right⟩

theorem everyGet {f : α → Prop} {xs : List α} (h : Every f xs) (n : Nat)
    {d : α} (hd : f d) : f (xs.getD n d) := by
  induction xs generalizing n with
  | nil => cases n <;> exact hd
  | cons a xs ih =>
    cases n with
    | zero => exact h.left
    | succ n => exact ih h.right n

theorem everyApp {f : α → Prop} {xs ys : List α} (h : Every f xs)
    (g : Every f ys) : Every f (xs ++ ys) := by
  induction xs with
  | nil => exact g
  | cons a xs ih => exact ⟨h.left,ih h.right⟩

theorem everyRev {f : α → Prop} {xs : List α} (h : Every f xs) : Every f xs.reverse := by
  have t (ys : List α) (a : Every f ys) : Every f (List.reverseAux xs ys) := by
    induction xs generalizing ys with
    | nil => exact a
    | cons x xs ih => exact ih h.right (x :: ys) ⟨h.left,a⟩
  exact t [] True.intro

theorem everyTake {f : α → Prop} {xs : List α} (h : Every f xs) (n : Nat) :
    Every f (xs.take n) := by
  induction n generalizing xs with
  | zero => exact True.intro
  | succ n ih =>
    cases xs with
    | nil => exact True.intro
    | cons x xs => exact ⟨h.left,ih h.right⟩

theorem everyDrop {f : α → Prop} {xs : List α} (h : Every f xs) (n : Nat) :
    Every f (xs.drop n) := by
  induction n generalizing xs with
  | zero => exact h
  | succ n ih =>
    cases xs with
    | nil => exact True.intro
    | cons x xs => exact ih h.right

theorem everyEnum {f : α → Prop} {xs : List α} (h : Every f xs) :
    Every (fun ix : Nat × α => f ix.snd) xs.enum := by
  have t (n : Nat) : Every (fun ix : Nat × α => f ix.snd) (List.enumFrom n xs) := by
    induction xs generalizing n with
    | nil => exact True.intro
    | cons x xs ih => exact ⟨h.left,ih h.right (n+1)⟩
  exact t 0

theorem everyJoin {f : α → Prop} {xs : List (List α)} (h : Every (Every f) xs) :
    Every f xs.join := by
  induction xs with
  | nil => exact True.intro
  | cons x xs ih => exact everyApp h.left (ih h.right)

class View (α : Type) where
  sees : Zone → α → Prop
  move : ∀ {S T : Zone}, Sub S T → ∀ {a}, sees S a → sees T a

export View (sees)
instance : View Wire := ⟨fun S x => S x.id x.plain,fun h _ hx => h _ _ hx⟩
instance : View Aux := ⟨fun S x => S x.id false,fun h _ hx => h _ _ hx⟩
instance : View Unit := ⟨fun _ _ => True,fun _ _ _ => True.intro⟩
instance [View α] : View (List α) :=
  ⟨fun S => Every (sees S),fun e _ h => everyMove h (fun _ t => View.move e t)⟩
instance [View α] [View β] : View (α × β) :=
  ⟨fun S x => sees S x.fst ∧ sees S x.snd,
   fun e _ h => ⟨View.move e h.left,View.move e h.right⟩⟩
instance : View Constants :=
  ⟨fun S x => sees S x.zero ∧ sees S x.one,
   fun e _ h => ⟨View.move e h.left,View.move e h.right⟩⟩
instance : View Row :=
  ⟨fun S x => sees S x.x ∧ sees S x.y ∧ sees S x.z,
   fun e _ h => ⟨View.move e h.left,View.move e h.right.left,View.move e h.right.right⟩⟩

def InScope [View α] (S : Zone) (i : Nat) (x : α) := sees (Under S i) x

theorem raiseScope [View α] {x : α} (h : InScope P i x) (e : i ≤ j) :
    InScope P j x :=
  View.move (S:=Under P i) (T:=Under P j)
    (fun _ _ g => ⟨Nat.lt_of_lt_of_le g.left e,g.right⟩) h

theorem inside [View α] {xs : List α} {d : α} (h : InScope P i xs) (n : Nat)
    (a : InScope P i d) : InScope P i (xs.getD n d) :=
  everyGet (f:=sees (Under P i)) (xs:=xs) h n a

theorem reversed [View α] {xs : List α} (h : InScope P i xs) : InScope P i xs.reverse :=
  everyRev (f:=sees (Under P i)) (xs:=xs) h

theorem taking [View α] {xs : List α} (h : InScope P i xs) (n : Nat) :
    InScope P i (xs.take n) := everyTake (f:=sees (Under P i)) (xs:=xs) h n

theorem dropping [View α] {xs : List α} (h : InScope P i xs) (n : Nat) :
    InScope P i (xs.drop n) := everyDrop (f:=sees (Under P i)) (xs:=xs) h n

theorem app [View α] {xs ys : List α} (h : InScope P i xs) (g : InScope P i ys) :
    InScope P i (xs ++ ys) := everyApp (f:=sees (Under P i)) (xs:=xs) (ys:=ys) h g
#print axioms everyMap
#print axioms everyMove
#print axioms everyGet
#print axioms everyApp
#print axioms everyRev
#print axioms everyTake
#print axioms everyDrop
#print axioms everyEnum
#print axioms everyJoin
#print axioms raiseScope
#print axioms inside
#print axioms reversed
#print axioms taking
#print axioms dropping
#print axioms app
end SatReview.Gen.Names

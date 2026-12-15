import ArcIdentity
namespace SatReview.Gen.Hist
open Names
variable {n : Nat} {A : Type}

def anyYes (p : A → Bool) : List A → Bool
  | [] => false
  | a::xs => p a || anyYes p xs

def allYes (p : A → Bool) : List A → Bool
  | [] => true
  | a::xs => p a && allYes p xs

theorem orYes (a b : Bool) : (a || b) = true ↔ a = true ∨ b = true := by
  cases a <;> cases b <;> decide

theorem andYes (a b : Bool) : (a && b) = true ↔ a = true ∧ b = true := by
  cases a <;> cases b <;> decide

theorem anyLaw (p : A → Bool) (xs : List A) :
    anyYes p xs = true ↔ ∃ a, a ∈ xs ∧ p a = true := by
  induction xs with
  | nil =>
    constructor
    · intro e; cases e
    · intro e; cases e with
      | intro _ t => cases t.left
  | cons x xs ih =>
    rw [anyYes]
    apply Iff.trans (orYes _ _)
    constructor
    · intro h
      cases h with
      | inl t => exact ⟨x,List.Mem.head _,t⟩
      | inr t =>
        cases ih.mp t with
        | intro a l => exact ⟨a,List.Mem.tail _ l.left,l.right⟩
    · intro h
      cases h with
      | intro a l =>
        cases l.left with
        | head => exact Or.inl l.right
        | tail _ t => exact Or.inr (ih.mpr ⟨a,t,l.right⟩)

theorem allLaw (p : A → Bool) (xs : List A) :
    allYes p xs = true ↔ ∀ a, a ∈ xs → p a = true := by
  induction xs with
  | nil =>
    exact ⟨(fun _ _ h => by cases h),fun _ => rfl⟩
  | cons x xs ih =>
    rw [allYes]
    apply Iff.trans (andYes _ _)
    constructor
    · intro h a l
      cases l with
      | head => exact h.left
      | tail _ t => exact ih.mp h.right a t
    · intro h
      exact ⟨h x (List.Mem.head _),ih.mpr (fun a l => h a (List.Mem.tail _ l))⟩

def equalLit (a b : Lit n) := (a.idx.val == b.idx.val) && (a.sign == b.sign)
def containedIn (a b : Clause n) := allYes (fun l => anyYes (equalLit l) b) a
def sameTest (a b : Clause n) := containedIn a b && containedIn b a
def duplicateOf (a : Clause n) := anyYes (sameTest a)

theorem equalLitLaw (a b : Lit n) : equalLit a b = true ↔ a = b := by
  constructor
  · intro h
    have u := (andYes _ _).mp h
    have e := indexEq a.idx b.idx (Nat.eq_of_beq_eq_true u.left)
    have v : a.sign = b.sign := by
      have m := u.right
      cases x : a.sign <;> cases y : b.sign <;> rw [x,y] at m <;> cases m <;> rfl
    cases a
    cases b
    cases e
    cases v
    rfl
  · intro h
    cases h
    rw [equalLit,hitSelf]
    cases a.sign <;> rfl

theorem containLaw (a b : Clause n) : containedIn a b = true ↔ inside a b := by
  apply Iff.trans (allLaw _ _)
  constructor
  · intro h x hx
    cases (anyLaw _ _).mp (h x hx) with
    | intro y u =>
      rw [(equalLitLaw _ _).mp u.right]
      exact u.left
  · intro h x hx
    exact (anyLaw _ _).mpr ⟨x,h x hx,(equalLitLaw _ _).mpr rfl⟩

theorem sameTestLaw (a b : Clause n) : sameTest a b = true ↔ SameSigned a b := by
  apply Iff.trans (andYes _ _)
  exact ⟨fun h l => ⟨(containLaw a b).mp h.left l,(containLaw b a).mp h.right l⟩,
    fun h => ⟨(containLaw a b).mpr (fun l => (h l).mp),(containLaw b a).mpr (fun l => (h l).mpr)⟩⟩

theorem duplicateLaw (a : Clause n) (g : CNF n) :
    duplicateOf a g = true ↔ ∃ b, b ∈ g ∧ SameSigned a b := by
  apply Iff.trans (anyLaw _ _)
  constructor
  · intro h
    cases h with
    | intro b u => exact ⟨b,u.left,(sameTestLaw _ _).mp u.right⟩
  · intro h
    cases h with
    | intro b u => exact ⟨b,u.left,(sameTestLaw _ _).mpr u.right⟩
#print axioms orYes
#print axioms andYes
#print axioms anyLaw
#print axioms allLaw
#print axioms equalLitLaw
#print axioms containLaw
#print axioms sameTestLaw
#print axioms duplicateLaw
end SatReview.Gen.Hist

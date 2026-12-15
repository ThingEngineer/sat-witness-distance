import SignedCheck
namespace SatReview.Gen.Hist
open Names
variable {n : Nat} {g f : CNF n}

def keepLast : CNF n → CNF n
  | [] => []
  | a::cs =>
    let t := keepLast cs
    if duplicateOf a t then t else a::t

theorem lastSubset (g : CNF n) : inside (keepLast g) g := by
  induction g with
  | nil => exact fun _ h => h
  | cons a cs ih =>
    rw [keepLast]
    dsimp only
    intro b h
    cases e : duplicateOf a (keepLast cs) with
    | true => rw [e,if_pos rfl] at h; exact List.Mem.tail _ (ih b h)
    | false =>
      rw [e,if_neg (by decide : ¬ false = true)] at h
      cases h with
      | head => exact List.Mem.head _
      | tail _ p => exact List.Mem.tail _ (ih b p)

theorem lastCovers (g : CNF n) (c : Clause n) (h : c ∈ g) :
    ∃ b, b ∈ keepLast g ∧ SameSigned c b := by
  induction g with
  | nil => cases h
  | cons a cs ih =>
    rw [keepLast]
    dsimp only
    cases h with
    | head =>
      cases e : duplicateOf c (keepLast cs) with
      | true => rw [if_pos rfl]; exact (duplicateLaw _ _).mp e
      | false =>
        rw [if_neg (by decide : ¬ false = true)]
        exact ⟨c,List.Mem.head _,fun _ => Iff.rfl⟩
    | tail _ p =>
      cases ih p with
      | intro b t =>
        refine ⟨b,?_,t.right⟩
        cases duplicateOf a (keepLast cs) with
        | true => exact t.left
        | false => exact List.Mem.tail _ t.left

theorem lastUnique (g : CNF n) : uniqueRows (keepLast g) := by
  induction g with
  | nil => exact True.intro
  | cons a cs ih =>
    rw [keepLast]
    dsimp only
    cases e : duplicateOf a (keepLast cs) with
    | true => exact ih
    | false =>
      refine ⟨?_,ih⟩
      intro b h t
      have v := (duplicateLaw _ _).mpr ⟨b,h,t⟩
      rw [e] at v
      cases v

theorem unchangedSuffix (h : uniqueRows g) : keepLast g = g := by
  induction g with
  | nil => rfl
  | cons c cs ih =>
    have e : ¬ duplicateOf c cs = true := by
      intro p
      cases (duplicateLaw _ _).mp p with
      | intro b t => exact h.left b t.left t.right
    rw [keepLast,ih h.right]
    exact if_neg e

theorem retainLast (h : uniqueRows f) (g : CNF n) :
    inside f (keepLast (g ++ f)) ∧ ∀ i, degree i f ≤ degree i (keepLast (g ++ f)) := by
  induction g with
  | nil =>
    rw [List.nil_append,unchangedSuffix h]
    exact ⟨fun _ v => v,fun _ => Nat.le_refl _⟩
  | cons a cs ih =>
    rw [List.cons_append,keepLast]
    dsimp only
    cases duplicateOf a (keepLast (cs ++ f)) with
    | true => exact ih
    | false =>
      exact ⟨fun _ t => List.Mem.tail _ (ih.left _ t),
        fun i => Nat.le_trans (ih.right i) (Nat.le_add_left _ _)⟩

theorem lastBound (g : CNF n) :
    (keepLast g).length ≤ g.length ∧ ∀ i, degree i (keepLast g) ≤ degree i g := by
  induction g with
  | nil => exact ⟨Nat.le_refl _,fun _ => Nat.le_refl _⟩
  | cons a cs ih =>
    rw [keepLast]
    dsimp only
    cases duplicateOf a (keepLast cs) with
    | true => exact ⟨Nat.le_succ_of_le ih.left,fun i => Nat.le_trans (ih.right i) (Nat.le_add_left _ _)⟩
    | false => exact ⟨Nat.succ_le_succ ih.left,fun i => Nat.add_le_add_left (ih.right i) _⟩
#print axioms lastSubset
#print axioms lastCovers
#print axioms lastUnique
#print axioms unchangedSuffix
#print axioms retainLast
#print axioms lastBound
end SatReview.Gen.Hist

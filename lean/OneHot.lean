import TreeLaw
import Grouping
namespace SatReview.Gen

def hot (a : Env) (xs : Signals) (t : Nat) := t < xs.length ∧
  ∀ j, j < xs.length → active a (xs.getD j root) = decide (j = t)

theorem dark (a : Env) (xs : Signals) :
    mass a xs = 0 ↔ ∀ j, j < xs.length → active a (xs.getD j root) = false := by
  induction xs with
  | nil => exact ⟨fun _ j h => False.elim (Nat.not_lt_zero j h),fun _ => rfl⟩
  | cons x xs ih =>
    constructor
    · intro h
      rw [mass] at h
      have l := Nat.le_add_right (bit (active a x)) (mass a xs)
      have r := Nat.le_add_left (mass a xs) (bit (active a x))
      rw [h] at l r
      intro j hj
      cases j with
      | zero =>
        have c : active a x = false := by
          cases u : active a x with
          | false => rfl
          | true => rw [u] at l; exact False.elim (Nat.not_succ_le_self 0 l)
        exact c
      | succ j => exact ih.mp (Nat.eq_zero_of_le_zero r) j (Nat.lt_of_succ_lt_succ hj)
    · intro h
      have t : active a x = false := h 0 (Nat.zero_lt_succ _)
      rw [mass,t,ih.mpr (fun j hj => h (j+1) (Nat.succ_lt_succ hj))]
      rfl

theorem hotHead (a : Env) (x : Aux) (xs : Signals) :
    hot a (x :: xs) 0 ↔ active a x = true ∧ mass a xs = 0 := by
  constructor
  · intro h
    exact ⟨h.right 0 (Nat.zero_lt_succ _),(dark a xs).mpr
      (fun j hj => h.right (j+1) (Nat.succ_lt_succ hj))⟩
  · intro h
    refine ⟨Nat.zero_lt_succ _,?_⟩
    intro j hj
    cases j with
    | zero => exact h.left
    | succ j => exact (dark a xs).mp h.right j (Nat.lt_of_succ_lt_succ hj)

theorem decideSucc (j t : Nat) : decide (j+1 = t+1) = decide (j = t) := by
  cases Decidable.em (j=t) with
  | inl h => cases h; rw [decide_eq_true rfl,decide_eq_true rfl]
  | inr h =>
    rw [decide_eq_false (fun e => h (Nat.succ.inj e)),decide_eq_false h]

theorem hotTail (a : Env) (x : Aux) (xs : Signals) (t : Nat) :
    hot a (x :: xs) (t+1) ↔ active a x = false ∧ hot a xs t := by
  constructor
  · intro h
    refine ⟨h.right 0 (Nat.zero_lt_succ _),Nat.lt_of_succ_lt_succ h.left,?_⟩
    intro j hj
    exact (h.right (j+1) (Nat.succ_lt_succ hj)).trans (decideSucc j t)
  · intro h
    refine ⟨Nat.succ_lt_succ h.right.left,?_⟩
    intro j hj
    cases j with
    | zero => exact h.left
    | succ j => exact (h.right.right j (Nat.lt_of_succ_lt_succ hj)).trans (decideSucc j t).symm

theorem massOne (a : Env) (xs : Signals) : mass a xs = 1 ↔ ∃ t, hot a xs t := by
  induction xs with
  | nil =>
    constructor
    · intro h; cases h
    · intro h
      cases h with
      | intro t p => exact False.elim (Nat.not_lt_zero t p.left)
  | cons x xs ih =>
    constructor
    · intro h
      rw [mass] at h
      cases u : active a x with
      | true =>
        rw [u] at h
        exact ⟨0,(hotHead a x xs).mpr ⟨u,Rank.cancelEq (a:=1) (v:=0) h⟩⟩
      | false =>
        rw [u] at h
        have t : 0 + mass a xs = 1 := h
        rw [Nat.zero_add] at t
        cases ih.mp t with
        | intro j hj => exact ⟨j+1,(hotTail a x xs j).mpr ⟨u,hj⟩⟩
    · intro h
      cases h with
      | intro t ht =>
        cases t with
        | zero =>
          have p := (hotHead a x xs).mp ht
          rw [mass,p.left,p.right]
          rfl
        | succ t =>
          have p := (hotTail a x xs t).mp ht
          rw [mass,p.left,ih.mpr ⟨t,p.right⟩]
          rfl

def masked (xs : Signals) (f : Nat → Bool) (offset : Nat) :=
  (List.enumFrom offset xs).map (fun e => if f e.fst then e.snd else inv root)

theorem offRoot (a : Env) : active a (inv root) = false := by
  unfold active
  rw [invVal]
  cases av a root <;> rfl

theorem maskedCons (x : Aux) (xs : Signals) (f : Nat → Bool) (k : Nat) :
    masked (x :: xs) f k = (if f k then x else inv root) :: masked xs f (k+1) := rfl

theorem coldMask (a : Env) (xs : Signals) (f : Nat → Bool) (k : Nat)
    (h : mass a xs = 0) : mass a (masked xs f k) = 0 := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih =>
    have q := (dark a (x :: xs)).mp h
    have t : active a x = false := q 0 (Nat.zero_lt_succ _)
    have z := (dark a xs).mpr (fun j hj => q (j+1) (Nat.succ_lt_succ hj))
    rw [maskedCons,mass,ih (k+1) z]
    cases f k with
    | false => rw [if_neg (by decide),offRoot]; rfl
    | true => rw [if_pos rfl,t]; rfl

theorem maskedBit (a : Env) (xs : Signals) (f : Nat → Bool) (k t : Nat)
    (h : hot a xs t) : mass a (masked xs f k) = bit (f (k+t)) := by
  induction xs generalizing t k with
  | nil => exact False.elim (Nat.not_lt_zero t h.left)
  | cons x xs ih =>
    rw [maskedCons,mass]
    cases t with
    | zero =>
      have q := (hotHead a x xs).mp h
      rw [coldMask _ _ _ _ q.right,Nat.add_zero,Nat.add_zero]
      cases f k with
      | false => rw [if_neg (by decide),offRoot]
      | true => rw [if_pos rfl,q.left]
    | succ t =>
      have q := (hotTail a x xs t).mp h
      rw [ih (k+1) t q.right,Nat.succ_add,Nat.add_succ]
      have e : active a (if f k then x else inv root) = false := by
        cases f k with
        | false => exact offRoot _
        | true => exact q.left
      rw [e]
      exact Nat.zero_add _

#print axioms dark
#print axioms hotHead
#print axioms decideSucc
#print axioms hotTail
#print axioms massOne
#print axioms offRoot
#print axioms maskedCons
#print axioms coldMask
#print axioms maskedBit
end SatReview.Gen


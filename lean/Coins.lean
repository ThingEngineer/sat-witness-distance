import Restricted

namespace SatReview

-- Exactly one leaf per fair tape. Unread suffixes count with multiplicity.
-- The event is a proposition, so a tape with many good witnesses counts once.
def Tally : Nat → (Bits → Prop) → Nat → Prop
  | 0, E, k => (E [] ∧ k = 1) ∨ (¬ E [] ∧ k = 0)
  | t+1, E, k => ∃ a b, Tally t (fun u => E (false :: u)) a ∧
                         Tally t (fun u => E (true :: u)) b ∧ k = a+b

def tapes : Nat → Nat
  | 0 => 1
  | t+1 => tapes t + tapes t

theorem tapeCard (t : Nat) : tapes t = 2^t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [tapes, ih, Nat.pow_succ, Nat.mul_succ, Nat.mul_one]

theorem tallyBound (t : Nat) (E : Bits → Prop) (k : Nat) (h : Tally t E k) :
    k ≤ tapes t := by
  induction t generalizing E k with
  | zero =>
    rw [Tally] at h
    cases h with
    | inl p => rw [p.right]; exact Nat.le_refl 1
    | inr p => rw [p.right]; exact Nat.zero_le _
  | succ t ih =>
    rw [Tally] at h
    cases h with
    | intro a ha =>
      cases ha with
      | intro b p =>
        rw [p.right.right, tapes]
        exact Nat.add_le_add (ih _ a p.left) (ih _ b p.right.left)

theorem tallyUnique (t : Nat) (E : Bits → Prop) (k l : Nat)
    (h : Tally t E k) (g : Tally t E l) : k = l := by
  induction t generalizing E k l with
  | zero =>
    rw [Tally] at h g
    cases h with
    | inl p =>
      cases g with
      | inl q => exact p.right.trans q.right.symm
      | inr q => exact False.elim (q.left p.left)
    | inr p =>
      cases g with
      | inl q => exact False.elim (p.left q.left)
      | inr q => exact p.right.trans q.right.symm
  | succ t ih =>
    rw [Tally] at h g
    cases h with
    | intro a ha =>
      cases ha with
      | intro b p =>
        cases g with
        | intro c hc =>
          cases hc with
          | intro d q =>
            rw [p.right.right, q.right.right, ih _ a c p.left q.left,
                ih _ b d p.right.left q.right.left]

theorem tallyTransport (t : Nat) (E F : Bits → Prop)
    (same : ∀ u, u.length = t → (E u ↔ F u)) (k : Nat) (h : Tally t E k) :
    Tally t F k := by
  induction t generalizing E F k with
  | zero =>
    rw [Tally] at h
    rw [Tally]
    cases h with
    | inl p => exact Or.inl ⟨(same [] rfl).mp p.left, p.right⟩
    | inr p => exact Or.inr ⟨fun hf => p.left ((same [] rfl).mpr hf), p.right⟩
  | succ t ih =>
    rw [Tally] at h
    rw [Tally]
    cases h with
    | intro a ha =>
      cases ha with
      | intro b p =>
        exact ⟨a,b,ih _ _ (fun u hu => same (false :: u) (congrArg Nat.succ hu)) a p.left,
          ih _ _ (fun u hu => same (true :: u) (congrArg Nat.succ hu)) b p.right.left,
          p.right.right⟩

structure Chance where
  num : Nat
  den : Nat
  advantage : den < num+num
  belowOne : num < den

def AtLeast (u v t : Nat) (E : Bits → Prop) : Prop :=
  ∃ k, Tally t E k ∧ u * tapes t ≤ v * k

theorem probabilityTransfer (u v t : Nat) (E F : Bits → Prop)
    (same : ∀ b, b.length = t → (E b ↔ F b)) :
    AtLeast u v t E → AtLeast u v t F := by
  intro h
  cases h with
  | intro k p => exact ⟨k, tallyTransport t E F same k p.left, p.right⟩

theorem probabilityPrefix {n : Nat} (g : CNF n) (z : Bits → Word n) (u v t : Nat) :
    AtLeast u v t (fun b => ∃ a, Accept g a ∧ Half n (dist (extend n (z b)) a n)) ↔
    AtLeast u v t (fun b => Close Half g (z b)) := by
  constructor
  · exact probabilityTransfer u v t _ _ (fun b _ => finiteClose Half g (z b))
  · exact probabilityTransfer u v t _ _ (fun b _ => (finiteClose Half g (z b)).symm)

#print axioms tapeCard
#print axioms tallyBound
#print axioms tallyUnique
#print axioms tallyTransport
#print axioms probabilityTransfer
#print axioms probabilityPrefix
end SatReview

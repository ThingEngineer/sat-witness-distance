import BlockCertificate
namespace SatReview.Gen.Hist
open Names
def addresses (m : Nat) : CountSpace Nat where
  total := fun f => sumFirst f m
  zero := (addConst 0 m).trans (Nat.mul_zero m)
  add := fun f g => addSums f g m
  mono := fun f g h => firstMono f g m (fun i _ => h i)

theorem addressCount (m : Nat) : cardinal (addresses m) = m :=
  (addConst 1 m).trans (Nat.mul_one m)

theorem addressSwap (m : Nat) : swappable (addresses m) := by
  intro X ν f
  exact (totalSum ν m (fun x i => f i x)).symm

def unpackBlocks (m : Nat) : Nat → Nat → Nat → Nat
  | 0,_ => fun _ => 0
  | k+1,j => pushSeq (j%m) (unpackBlocks m k (j/m))

theorem unpackAverage {m : Nat} (p : 0 < m) (k : Nat) (f : (Nat → Nat) → Nat) :
    (repeatCount (addresses m) 0 k).total f =
      sumFirst (fun j => f (unpackBlocks m k j)) (m^k) := by
  induction k generalizing f with
  | zero => exact (Nat.zero_add _).symm
  | succ k ih =>
    let g := fun j r => f (pushSeq r (unpackBlocks m k j))
    have u := sumCongr
      (fun r => (repeatCount (addresses m) 0 k).total (fun v => f (pushSeq r v)))
      (fun r => sumFirst (fun j => g j r) (m^k)) m
      (fun r _ => ih (fun v => f (pushSeq r v)))
    rw [Nat.pow_succ]
    exact u.trans ((transpose g (m^k) m).symm.trans (quotientSum g _ _ p).symm)

theorem nearFar (N e x : Nat) :
    bit (prominent N e x) + middleBit (band N e x) = 1 := by
  unfold band prominent
  cases Nat.lt_or_ge (x+e) N with
  | inl l =>
    rw [if_pos l,decide_eq_true (show N+e < x ∨ x+e < N from Or.inr l)]
    rfl
  | inr l =>
    rw [if_neg (fun u => Nat.not_le_of_gt u l)]
    cases Nat.lt_or_ge (N+e) x with
    | inl t =>
      rw [if_pos t,decide_eq_true (show N+e < x ∨ x+e < N from Or.inl t)]
      rfl
    | inr t =>
      have v : ¬(N+e < x ∨ x+e < N) := by
        intro a
        cases a with
        | inl h => exact Nat.not_le_of_gt h t
        | inr h => exact Nat.not_le_of_gt h l
      rw [if_neg (fun u => Nat.not_le_of_gt u t),decide_eq_false v]
      rfl
#print axioms addressCount
#print axioms addressSwap
#print axioms unpackAverage
#print axioms nearFar
end SatReview.Gen.Hist

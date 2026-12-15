import Tails
namespace SatReview.Gen.Hist
open Names
def prominent (N gap L : Nat) := decide (N+gap < L ∨ L+gap < N)
def farCount (N gap : Nat) (f : Nat → Nat) : Nat → Nat → Nat
  | _,0 => 0
  | j,k+1 => bit (prominent N gap (f j)) + farCount N gap f (j+1) k

theorem complementLt {N u v : Nat} (eq : u+v = N+N) (gap : Nat) :
    N+gap < v ↔ u+gap < N := by
  have e : u+(N+gap) = N+(u+gap) := by rw [← Nat.add_assoc,Nat.add_comm u,Nat.add_assoc]
  constructor
  · intro h
    have p := Nat.add_lt_add_left h u
    rw [e,eq] at p
    exact Rank.cancelLt p
  · intro h
    have p := Nat.add_lt_add_left h N
    rw [← e,← eq] at p
    exact Rank.cancelLt p

theorem testPair {N u v : Nat} (eq : u+v = N+N) (gap : Nat) :
    (!(decide (u ≤ N+gap) && decide (v ≤ N+gap))) = prominent N gap u := by
  unfold prominent
  cases Nat.lt_or_ge (N+gap) u with
  | inl lt =>
    rw [decide_eq_false (Nat.not_le_of_gt lt),decide_eq_true (Or.inl lt : N+gap < u ∨ u+gap < N)]
    rfl
  | inr le =>
    rw [decide_eq_true le]
    cases Nat.lt_or_ge (N+gap) v with
    | inl lt =>
      have e : N+gap < u ∨ u+gap < N := Or.inr ((complementLt eq gap).mp lt)
      rw [decide_eq_false (Nat.not_le_of_gt lt),decide_eq_true e]
      rfl
    | inr ge =>
      have no : ¬ (N+gap < u ∨ u+gap < N) := fun h =>
        h.elim (fun p => Nat.not_le_of_gt p le)
          (fun p => Nat.not_le_of_gt ((complementLt eq gap).mpr p) ge)
      rw [decide_eq_true ge,decide_eq_false no]
      rfl

def cutoffLoss (gap : Input → Nat) (d : Input) := (owners d).length + gap d
def extremes (gap : Input → Nat) (d : Input) (z : Word (owners d).length) :=
  farCount (owners d).length (gap d) (fun j => cachedLoss d z (2*j)) 0 (2^(d.r-1))

theorem exactDeleted {d : Input} (o : LayoutOK d) (gap : Input → Nat)
    (z : Word (owners d).length) :
    2^d.r - (selected (cut cachedLoss (cutoffLoss gap)) d z).length = extremes gap d z := by
  have le : (owners d).length ≤ cutoffLoss gap d := Nat.le_add_right _ _
  rw [deletedPairs o le]
  have e (j k : Nat) :
      lostPairs (cut cachedLoss (cutoffLoss gap) d z) j k =
      farCount (owners d).length (gap d) (fun i => cachedLoss d z (2*i)) j k := by
    induction k generalizing j with
    | zero => rfl
    | succ k ih =>
      rw [lostPairs,farCount,ih]
      exact congrArg (fun b => bit b + _) (testPair (pairedLoss o z j) (gap d))
  exact e _ _

#print axioms complementLt
#print axioms testPair
#print axioms exactDeleted
end SatReview.Gen.Hist

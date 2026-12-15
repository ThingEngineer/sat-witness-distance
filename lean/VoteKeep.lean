import EligibleMass
namespace SatReview.Gen.Hist
open Names
variable {B P : Nat} {e : Nat → Bool}

def voteTotal (P : Nat) (e : Nat → Bool) := sumFirst (fun i => bit (e i)) P

def keeping (P : Nat) (e : Nat → Bool) : Nat → Bool :=
  if voteTotal P e = P then (fun i => decide (i = 0)) else (fun i => !(e i))

theorem gatherCount (e : Nat → Bool) (s k : Nat) :
    (gather (fun i => !(e i)) s k).length + sumFirst (fun i => bit (e (s+i))) k = k := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    have a := ih (s+1)
    have z := sumCongr (fun i => bit (e (s+(i+1))))
      (fun i => bit (e (s+1+i))) k (by intro i _; dsimp only; rw [Nat.succ_add,Nat.add_succ])
    rw [gather,shiftSum,z,Nat.add_zero]
    cases e s with
    | false =>
      rw [if_pos (show (!false) = true from rfl),List.length_cons,show bit false = 0 from rfl,Nat.zero_add,Nat.succ_add,a]
    | true =>
      rw [if_neg (by decide : ¬ (!true) = true),show bit true = 1 from rfl,
        Nat.add_comm 1,← Nat.add_assoc,a]

theorem tallyKeep (P : Nat) (e : Nat → Bool) :
    (gather (fun i => !(e i)) 0 P).length + voteTotal P e = P := by
  have h := gatherCount e 0 P
  have t := sumCongr (fun i => bit (e (0+i))) (fun i => bit (e i))
    P (by intro i _; dsimp only; rw [Nat.zero_add])
  rw [t] at h
  exact h

theorem zeroAlone (p : 0 < P) : gather (fun i => decide (i = 0)) 0 P = [0] := by
  have q (s k : Nat) : gather (fun i => decide (i = 0)) (s+1) k = [] := by
    induction k generalizing s with
    | zero => rfl
    | succ k ih =>
      rw [gather,decide_eq_false (Nat.succ_ne_zero s),if_neg (by decide : ¬ false = true),ih]
  cases P with
  | zero => exact False.elim (Nat.not_lt_zero _ p)
  | succ k => rw [gather,if_pos (show decide (0 = 0) = true from rfl),q]

theorem voteKeeps {i : Nat} (h : i < P) (u : e i = false) :
    keeping P e i = true := by
  have t := tallyKeep P e
  have v := gatherKeeps (fun i => !(e i)) 0 P i (Nat.zero_le _) (by rw [Nat.zero_add]; exact h)
    (by dsimp only; rw [u]; rfl)
  cases v with
  | intro j r =>
    have ne : voteTotal P e ≠ P := by
      intro l
      rw [l,Nat.add_comm] at t
      have z := Nat.lt_of_le_of_lt (Nat.zero_le _) r.left
      exact Nat.ne_of_lt (Nat.add_lt_add_left z P) t.symm
    rw [keeping,if_neg ne,u]
    rfl

theorem speedKeep (p : 2 ≤ P) (q : 2 ≤ B) (r : P ≤ B*voteTotal P e) :
    0 < (gather (keeping P e) 0 P).length ∧
    P ≤ B*(P-(gather (keeping P e) 0 P).length) := by
  unfold keeping
  cases decEq (voteTotal P e) P with
  | isTrue a =>
    rw [if_pos a,zeroAlone (Nat.lt_of_lt_of_le (by decide) p)]
    have z : 1 ≤ P-1 := plusCancel (a := 1)
      (Nat.le_trans p (Nat.le_of_eq (widthSplit (Nat.le_trans (by decide) p)).symm))
    have l := Nat.le_trans (Nat.add_le_add_right z (P-1))
      (Nat.le_of_eq (twiceN (P-1)).symm)
    rw [widthSplit (Nat.le_trans (by decide) p : 1 ≤ P)] at l
    exact ⟨Nat.zero_lt_succ _,Nat.le_trans l (Nat.mul_le_mul_right _ q)⟩
  | isFalse a =>
    rw [if_neg a]
    have h := tallyKeep P e
    have z : 0 < (gather (fun i => !(e i)) 0 P).length := by
      cases Nat.eq_zero_or_pos (gather (fun i => !(e i)) 0 P).length with
      | inr l => exact l
      | inl l =>
        rw [l,Nat.zero_add] at h
        exact False.elim (a h)
    have e' : P - (gather (fun i => !(e i)) 0 P).length = voteTotal P e := by
      exact (congrArg (fun x => x - (gather (fun i => !(e i)) 0 P).length) h.symm).trans (Rank.subtractPrefix _ _)
    exact ⟨z,by rw [e']; exact r⟩
#print axioms gatherCount
#print axioms tallyKeep
#print axioms zeroAlone
#print axioms voteKeeps
#print axioms speedKeep
end SatReview.Gen.Hist

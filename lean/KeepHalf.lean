import Antipodal
namespace SatReview.Gen.Hist
open Names
variable {d : Input} {bar : Input → Nat} {z : Word (owners d).length}
theorem oneKept (o : LayoutOK d) (above : (owners d).length ≤ bar d)
    (z : Word (owners d).length) (k : Nat) :
    cut cachedLoss bar d z (2*k) = true ∨ cut cachedLoss bar d z (2*k+1) = true := by
  cases Nat.lt_or_ge (bar d) (cachedLoss d z (2*k)) with
  | inr le => exact Or.inl (decide_eq_true le)
  | inl lt =>
    cases Nat.lt_or_ge (bar d) (cachedLoss d z (2*k+1)) with
    | inr le => exact Or.inr (decide_eq_true le)
    | inl gt =>
      have a := Nat.add_lt_add_left (Nat.lt_of_le_of_lt above gt) (owners d).length
      have b := Nat.add_lt_add_right (Nat.lt_of_le_of_lt above lt) (cachedLoss d z (2*k+1))
      have e := Nat.lt_trans a b
      rw [pairedLoss o] at e
      exact False.elim (Nat.lt_irrefl _ e)

theorem gatherHalf (keep : Nat → Bool)
    (h : ∀ j, keep (2*j) = true ∨ keep (2*j+1) = true) (s k : Nat) :
    k ≤ (gather keep (2*s) (2*k)).length := by
  induction k generalizing s with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have a := ih (s+1)
    rw [Nat.mul_succ 2 s] at a
    rw [Nat.mul_succ 2 k,gather,gather]
    cases decEq (keep (2*s)) true with
    | isTrue yes =>
      rw [if_pos yes,List.length_cons]
      cases decEq (keep (2*s+1)) true with
      | isTrue u =>
        rw [if_pos u,List.length_cons]
        exact Nat.succ_le_succ (Nat.le_trans a (Nat.le_succ _))
      | isFalse u =>
        rw [if_neg u]
        exact Nat.succ_le_succ a
    | isFalse no =>
      have u : keep (2*s+1) = true := (h s).elim (fun e => False.elim (no e)) (fun e => e)
      rw [if_neg no,if_pos u,List.length_cons]
      exact Nat.succ_le_succ a

theorem retainedHalf (o : LayoutOK d) (above : (owners d).length ≤ bar d)
    (z : Word (owners d).length) :
    2^(d.r-1) ≤ (selected (cut cachedLoss bar) d z).length := by
  have e : 2^d.r = 2*2^(d.r-1) := by
    have h := widthSplit (r:=1) o.pos
    rw [Nat.add_comm] at h
    exact (congrArg (fun k : Nat => 2^k) h.symm).trans
      ((Nat.pow_succ _ _).trans (Nat.mul_comm _ _))
  unfold selected
  rw [e]
  exact gatherHalf _ (oneKept o above z) 0 _

#print axioms oneKept
#print axioms gatherHalf
#print axioms retainedHalf
end SatReview.Gen.Hist

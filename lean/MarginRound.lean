import TailCriterion
namespace SatReview.Gen.Hist
open Names
variable {d : Input} {g : CNF d.n} {z : Word (owners d).length} {j : Nat}

-- A checkable sufficient test for a concrete half-distance response.
theorem cheapExplainer (l : Legal d g) (o : LayoutOK d) (goodRank : good d g j)
    (near : cachedLoss d z (j % 2^d.r) + errorCap d ≤ (owners d).length) :
    Close Half (formula d) z := by
  cases (rankBijection l o.axis j).mp goodRank with
  | intro v hv =>
    have a := (residueError o v hv.left (cachedCorrect o z _)).left
    rw [hv.right.left,Nat.mul_comm,Nat.mul_succ,Nat.mul_one] at a
    exact ⟨v,hv.left,Nat.le_trans a near⟩

theorem singleRound (l : Legal d g) (o : LayoutOK d)
    (near : Has (formula d) → Close Half (formula d) z) :
    let rule := driver (cutoffLoss errorCap)
    let q := rule d z
    Has (formula (update d q.fst q.snd)) ↔ Has (formula d) := by
  have above : (owners d).length ≤ cutoffLoss errorCap d := Nat.le_add_right _ _
  have ne := Nat.lt_of_lt_of_le (powPos _) (retainedHalf o above z)
  have m : margins (cut cachedLoss (cutoffLoss errorCap)) d z 0 := by
    intro t _ no
    refine ⟨_,cachedCorrect o z t,?_⟩
    cases Nat.lt_or_ge (cutoffLoss errorCap d) (cachedLoss d z t) with
    | inl h => exact h
    | inr h =>
      have yes : cut cachedLoss (cutoffLoss errorCap) d z t = true := decide_eq_true h
      rw [no] at yes
      cases yes
  exact querySurvival l o (selectedStep ne) z (fromMargins m) (fun h => explainsHalf _ _ (near h))

#print axioms cheapExplainer
#print axioms singleRound
end SatReview.Gen.Hist

import SelectEnds
namespace SatReview.Gen.Hist.VM.Selector
open Names Iso Aff
def decTime (u : Nat) := 1+borrowTime u+1
def endTime (u : Nat) := 1+(u+1)+(u+1)+1
def compareTime (u n : Nat) := decTime u*n+endTime u

theorem compareRun (h : Head) (b : Bits) (n : Nat) (r : Bank) (u : Nat)
    (l : b.length ≤ u) (e : n ≤ u) :
    Runs compareCode (cmp h b 0 n r) (compareTime u n)
      (result h (enough (val b) n) r) := by
  have z : At compareCode 0 (.take 10 6 1 1) := rfl
  induction n generalizing b with
  | zero =>
    have t := Route.one (Step.take (beforeN h b) [] r z)
    have p := Nat.add_le_add_left (Nat.succ_le_succ l) 1
    have v : 1+(b.length+1) ≤ endTime u := Nat.le_trans
      (Nat.le_trans p (Nat.le_add_right _ (u+1))) (Nat.le_succ _)
    rw [enough,if_neg (Nat.not_lt_zero _),compareTime,Nat.mul_zero,Nat.zero_add]
    exact (t.join (directExit h b r)).weaken v
  | succ n ih =>
    have a := Route.one (Step.take (beforeN h b) (tally (n+1)) r z)
    have step : compareTime u (n+1) = decTime u + compareTime u n := by
      rw [compareTime,compareTime,Nat.mul_succ,Nat.add_comm (decTime u*n),Nat.add_assoc]
    have k : borrowTime b.length ≤ borrowTime u := Nat.add_le_add_right (Nat.mul_le_mul_left 4 l) _
    have i := Nat.le_of_succ_le e
    rw [step]
    cases borrow h b 0 n r with
    | inl v =>
      rw [v.left,enough,if_pos (Nat.succ_pos n)]
      have s := (a.join v.right).weaken
        (show 1+borrowTime b.length ≤ decTime u from Nat.le_trans (Nat.add_le_add_left k 1) (Nat.le_succ _))
      have g : b.length+1+(n+1)+1 ≤ endTime u :=
        Nat.add_le_add_right (Nat.add_le_add
          (Nat.le_trans (Nat.succ_le_succ l) (Nat.le_add_left _ _)) (Nat.succ_le_succ i)) 1
      exact s.join ((voteExit h b.length n r).weaken (Nat.le_trans g (Nat.le_add_left _ _)))
    | inr v =>
      cases v with
      | intro y t =>
        rw [t.left,enoughStep]
        have m := pull6 (show At compareCode 4 (.take 6 0 5 5) from rfl) h.x h.y h.tape h.level
          [] y [] ([]::[]::[]::tally n::r)
        have z0 := ((a.join t.right.right).join m).weaken
          (Nat.add_le_add_right (Nat.add_le_add_left k 1) 1)
        exact z0.join (ih y (Nat.le_trans (Nat.le_of_eq t.right.left) l) i)
#print axioms compareRun
end SatReview.Gen.Hist.VM.Selector

import BallotCancel
namespace SatReview.Gen.Hist.VM.Ballot
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def respond := Forge.fork 3 (fun b => put 0 b ;; wipe 3)
def result (v : Bool) (r : Bank) : Bank := [v]::[]::[]::[]::r
theorem yes {d k : Nat} (r : Bank) (l : k ≤ d) :
    Good d respond (Ballot.rest (k+1) r) (result true r) := by
  have p : (markers k []).length ≤ d := by rw [markersLen]; exact l
  exact chooseBit [[],[],[]] (markers k []) r true (fun b => put 0 b ;; wipe 3)
    ((write d [] [] ([]::[]::markers k []::r) true).next
      (clearAt [[true],[],[]] (markers k []) r p))
theorem no (d : Nat) (r : Bank) : Good d respond (Ballot.rest 0 r) (result false r) :=
  Start.chooseEmpty [[],[],[]] r (fun b => put 0 b ;; wipe 3)
    ((write d [] [] ([]::[]::[]::r) false).next
      (clearAt [[false],[],[]] [] r (Nat.zero_le _)))
theorem test {d n s : Nat} (r : Bank) (l : s ≤ d) :
    Good d respond (Ballot.rest (s-n) r) (result (decide (n < s)) r) := by
  cases Nat.lt_or_ge n s with
  | inl h =>
    rw [decide_eq_true h]
    cases Nat.le.dest h with
    | intro k e =>
      rw [Nat.succ_add] at e
      rw [← e,← Nat.add_succ,Rank.subtractPrefix]
      exact yes r (Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_succ _))
        (Nat.le_trans (Nat.le_of_eq e) l))
  | inr h =>
    rw [decide_eq_false (fun v => Nat.not_le_of_gt v h),smallSubZero h]
    exact no d r
#print axioms yes
#print axioms no
#print axioms test
end SatReview.Gen.Hist.VM.Ballot

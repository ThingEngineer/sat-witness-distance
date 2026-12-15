import LeastBuild
namespace SatReview.Gen.Hist.VM.Least
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def cost (k n : Nat) := (2*k+2)*n+1
theorem size (k : Nat) (xs : List Nat) :
    (Character.codes k xs).length = cost k xs.length := by
  induction xs with
  | nil => rw [List.length_nil,cost,Nat.mul_zero]; rfl
  | cons x xs ih =>
    rw [Character.codes,Character.tokenAt,List.length_cons,frameLength,Direct.word,
      serializeLength,ih,List.length_cons,cost,cost,Nat.mul_succ,Nat.add_comm (2*k+1),Nat.add_assoc,Nat.add_comm 1]
def prefixB (k n : Nat) := Least.work k (Walsh.buildCodes k n) []
theorem iterate {d k n : Nat} (j : Nat) (r : Bank) (l : k ≤ d) (p : (Roster.ticks (2^k)).length ≤ d)
    (q : cost k n ≤ d) (h : Walsh.triples n < 2^k) (b : j ≤ n) :
    Forge.Walk d 18 buildStep j (prefixB k 0 ++ (Roster.ticks n::r))
      (prefixB k j ++ (Roster.ticks (n-j)::r)) := by
  induction j with
  | zero => exact Forge.Walk.nil _ _ _ _
  | succ j ih =>
    have a := ih (Nat.le_of_succ_le b)
    let xs := Walsh.buildCodes k j
    have u : xs.length+1 ≤ n := by rw [Walsh.builtSize]; exact b
    have v : (master k xs).length ≤ d := by
      rw [master,size,List.length_cons]
      exact Nat.le_trans (Nat.succ_le_succ (Nat.mul_le_mul_left _ u)) q
    have t := buildOk xs (Roster.ticks (n-(j+1))::r) l v p
      (Nat.lt_of_le_of_lt (Walsh.triplesMono u) h)
    have w : n-j = n-(j+1)+1 := by
      cases Nat.le.dest b with
      | intro s e =>
        rw [← e,Rank.subtractPrefix,Nat.succ_add,← Nat.add_succ,Rank.subtractPrefix]
    rw [w] at a
    have m := a.append (once (prefixB k j) (Roster.ticks (n-(j+1))) r t)
    unfold prefixB
    rw [show Nat.succ j = j+1 from rfl,built]
    exact m
#print axioms size
#print axioms iterate
end SatReview.Gen.Hist.VM.Least

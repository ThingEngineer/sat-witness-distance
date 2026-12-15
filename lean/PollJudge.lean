import PollReturn
namespace SatReview.Gen.Hist.VM.Poll
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
variable {k n s u : Nat} {r : Bank} {w : Bits}
def judge := Flow.join Return Ballot.finish
def result (p m : Bits) (v : Bool) (r : Bank) :=
  Ballot.result v (p::m::[]::[]::[]::[]::r)
theorem judgeOk (p m : Bits) (n s : Nat) (r : Bank) :
    Executes judge (bank p m n s r) (result p m (decide (n ≤ s)) r) := by
  have e : decide (n < s+1) = decide (n ≤ s) := by
    cases Nat.lt_or_ge s n with
    | inl h => rw [decide_eq_false (Nat.not_le_of_gt h),
        decide_eq_false (fun (v : n < s+1) => Nat.not_le_of_gt h (Nat.le_of_succ_le_succ v))]
    | inr h => rw [decide_eq_true h,decide_eq_true (show n < s+1 from Nat.succ_le_succ h)]
  rw [← e]
  exact Flow.link (ReturnOk p m (Roster.ticks n) (markers (s+1) []) r)
    (Ballot.finishOk [] n (s+1) (p::m::[]::[]::[]::[]::r))
def machine (a b : Nat) := Flow.join (generator a b) judge
theorem evaluate (d : Input) (i a b : Nat) (r : Bank) (f : Framed k w) :
    Executes (machine a b) (Poll.input (Poll.pred d i) (margin d) w k r)
      (result (Poll.pred d i) (margin d) (decide (a*k ≤ b*hits d i k w)) r) :=
  Flow.link (generate d i a b r f) (judgeOk _ _ _ _ _)
#print axioms judgeOk
#print axioms evaluate
end SatReview.Gen.Hist.VM.Poll

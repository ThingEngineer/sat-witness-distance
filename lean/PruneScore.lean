import PruneLoop
namespace SatReview.Gen.Hist.VM.Prune
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
open SatReview.Gen.Hist.VM.Ballot
def scoreCode := Flow.join Prune.process Ballot.finish
def selected (d : Input) (i : Nat) (x : Bits) (n : Nat) :=
  decide (cachedLoss d (fun a => readBit x a.val) i ≤ (owners d).length+n)
theorem invert (n s : Nat) : decide (n < s) = !(decide (s ≤ n)) := by
  cases Nat.lt_or_ge n s with
  | inl h => rw [decide_eq_true h,decide_eq_false (Nat.not_le_of_gt h)]; rfl
  | inr h => rw [decide_eq_false (fun a : n < s => Nat.not_le_of_gt a h),decide_eq_true h]; rfl
theorem tested (d : Input) (i : Nat) (x : Bits) (n : Nat) (r : Bank) :
    Executes scoreCode (cells (predictions d i) x n 0 r)
      (Ballot.result (!(Prune.selected d i x n)) r) := by
  have p := Prune.runLoop (scoreEnv d i) (cutoff d) (owners d) x n 0 r
  have q := Flow.link p (Ballot.finishOk _ _ _ r)
  rw [Ballot.exactLoss,Prune.edge,Nat.add_comm n,invert] at q
  exact q
#print axioms invert
#print axioms tested
end SatReview.Gen.Hist.VM.Prune

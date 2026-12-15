import SelectThreshold
namespace SatReview.Gen.Hist.VM.Selector
open Names Iso Aff
def widthCap (L s : Nat) := (factorWord L).length+limit s
def decision (L : Nat) := connect rowCode (thresholdCode L)
def decisionTime (u : Nat) := rowTime u + thresholdTime u

def vote (L N M : Nat) := pick L (Walsh.addressWidth (Walsh.dimension N M)) N

theorem voteYes (L N M : Nat) (h : Walsh.addressBits (Walsh.dimension N M) L ≤ N) :
    vote L N M = true := if_pos h

theorem voteNo (L N M : Nat) (h : ¬ Walsh.addressBits (Walsh.dimension N M) L ≤ N) :
    vote L N M = false := if_neg h

theorem scaleBound (s : Nat) : s ≤ limit s := by
  have a := Nat.mul_le_mul_left s (show 1 ≤ 8 by decide)
  rw [Nat.mul_one] at a
  exact Nat.le_trans (Nat.le_trans a (Nat.le_add_left _ _)) (Nat.le_succ _)

theorem decisionRun (h : Head) (L N M u : Nat) (r : Bank)
    (v : widthCap L (N+2+M) ≤ u) :
    Runs (decision L) (work h [] [] (N+2+M) 0 (tally N::r)) (decisionTime u)
      (result h (vote L N M) r) := by
  let s := N+2+M
  have e := Nat.le_trans (Nat.le_add_left _ _) v
  have a := rowRun h (tally N::r) s u e
  have g := Nat.le_trans (scaleBound s) e
  have l : N ≤ s := Nat.le_trans (Nat.le_add_right _ 2) (Nat.le_add_right _ _)
  have b := thresholdRun h (rowBits (N+2+M)) L s N r u g (Nat.le_trans l g)
    (Nat.le_trans (Nat.add_le_add_left (rowLen s) _) v)
  rw [rowWidth] at b
  exact a.thenRun b
#print axioms voteYes
#print axioms voteNo
#print axioms scaleBound
#print axioms decisionRun
end SatReview.Gen.Hist.VM.Selector

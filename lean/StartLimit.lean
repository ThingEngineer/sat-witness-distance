import StartWrite
namespace SatReview.Gen.Hist.VM.Start
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit
theorem kMono {i j : Nat} (h : i ≤ j) : K i ≤ K j :=
  Nat.succ_le_succ (Nat.mul_le_mul_left 2 h)
theorem keyShort {d i : Nat} (h : K i ≤ d) : (valKey i).length ≤ d :=
  Nat.le_trans (binSize _) h

theorem earlier {d i : Nat} (h : K (i+1) ≤ d) : K i ≤ d :=
  Nat.le_trans (kMono (Nat.le_succ _)) h

def high (x : Wire) : Wire := {x with pos := true}
theorem rankPositive (e j : Nat) :
    high (rankWire e j) = rankWire e j := by
  cases j with
  | zero => rfl
  | succ j =>
    cases Nat.lt_or_ge j e with
    | inl h => rw [middleRank h]; rfl
    | inr h =>
      cases Nat.le.dest h with
      | intro k t =>
        rw [← t, ← Nat.succ_add,highRank]
        rfl

theorem wireShort {e d : Nat} (h : K (e+2) ≤ d) (v j : Nat) :
    (digitsOf (digitWire e v j)).length ≤ d := by
  unfold digitWire constWire
  cases digit v j
  · exact keyShort (earlier h)
  · exact keyShort h

theorem rankShort {e d : Nat} (h : K (e+2) ≤ d) (j : Nat) :
    (digitsOf (rankWire e j)).length ≤ d := by
  cases j with
  | zero => exact Nat.zero_le _
  | succ j =>
    cases Nat.lt_or_ge j e with
    | inl a =>
      rw [middleRank a]
      exact keyShort (Nat.le_trans (kMono a) (earlier (earlier h)))
    | inr a =>
      cases Nat.le.dest a with
      | intro k t =>
        rw [← t,← Nat.succ_add,highRank]
        exact keyShort (earlier h)
#print axioms kMono
#print axioms keyShort
#print axioms earlier
#print axioms rankPositive
#print axioms wireShort
#print axioms rankShort
end SatReview.Gen.Hist.VM.Start

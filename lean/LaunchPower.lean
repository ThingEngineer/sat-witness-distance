import HarvestExact
namespace SatReview.Gen.Hist.VM.Launch
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
theorem digits (n : Nat) : Forge.binary (2^n) = tally n ++ [true] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.pow_succ,Nat.mul_comm]
    cases e : Forge.binary (2^n) with
    | nil =>
      have k := binValue (2^n)
      rw [e] at k
      exact False.elim (Nat.ne_of_lt (powPos n) k)
    | cons b x =>
      have a := Scale.doubleBits _ _ _ e
      exact Eq.trans a (congrArg (List.cons false) (Eq.trans e.symm ih))
theorem reverse (n : Nat) (t : Bits) :
    rev (tally n ++ [true]) t = true::(tally n ++ t) := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    have aux (i : Nat) : tally i ++ (false::t) = false::(tally i ++ t) := by
      induction i with
      | zero => rfl
      | succ i u => exact congrArg (List.cons false) u
    exact Eq.trans (ih (false::t)) (congrArg (List.cons true) (aux n))
def body (n : Nat) := frame (tally n) [false]
theorem encode (n : Nat) : putNumber (2^n) [false] = true::true::body n := by
  have a : rev (Forge.binary (2^n)) [] = true::tally n := by
    rw [digits,reverse,Knowledge.empty]
  exact congrArg (fun t => frame t [false]) a
#print axioms digits
#print axioms reverse
#print axioms encode
end SatReview.Gen.Hist.VM.Launch

import DepthCalcPair
namespace SatReview.Gen.Hist.VM.DepthCalc
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def divide : Nat → Listing
  | 0 => []
  | s+1 => connect (connect pairs restore5) (divide s)

def fee (m : Nat) := (3*m+2)+(2*m+1)

theorem divideRun (h : Head) (a : Nat) (z : Bits) (r : Bank) (m s n : Nat) (l : n ≤ m) :
    Runs (divide s) (state h n 0 a z r) (fee m*s) (state h (reduce s n) 0 a z r) := by
  induction s generalizing n with
  | zero => exact Route.stay _
  | succ s ih =>
    have p : half n ≤ m := Nat.le_trans (shrink 1 n) l
    have v := pairRun h a z r n 0
    have w := restore5Run h (half n) 0 a z r
    rw [Nat.zero_add] at v w
    rw [divide,reduce,Nat.mul_succ,Nat.add_comm]
    exact (Runs.grow (v.thenRun w) (Nat.add_le_add
      (Nat.add_le_add_right (Nat.mul_le_mul_left 3 l) 2)
      (Nat.add_le_add_right (Nat.mul_le_mul_left 2 p) 1))).thenRun (ih _ p)

def body (s : Nat) := connect (connect (Aff.push 4 false) (divide (s+1))) (Aff.push 6 false)
def charge (s m : Nat) := 1+fee m*(s+1)+1

theorem bodyRun (h : Head) (a : Nat) (z : Bits) (r : Bank) (m s n : Nat) (l : n+1 ≤ m) :
    Runs (body s) (state h n 0 a z r) (charge s m)
      (state h (reduce (s+1) (n+1)) 0 (a+1) z r) := by
  have u : Runs (Aff.push 4 false) (state h n 0 a z r) 1 (state h (n+1) 0 a z r) :=
    push4 (show At (Aff.push 4 false) 0 (.put 4 false 1) from rfl)
      h.x h.y h.tape h.level (tally n) ([]::tally a::z::r)
  exact (u.thenRun (divideRun h a z r m (s+1) _ l)).thenRun
    (push6 (show At (Aff.push 6 false) 0 (.put 6 false 1) from rfl)
      h.x h.y h.tape h.level (tally (reduce (s+1) (n+1))) [] (tally a) (z::r))
#print axioms divideRun
#print axioms bodyRun
end SatReview.Gen.Hist.VM.DepthCalc

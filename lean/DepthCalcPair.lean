import DepthCalcLaw
namespace SatReview.Gen.Hist.VM.DepthCalc
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def state (h : Head) (n b a : Nat) (z : Bits) (r : Bank) :=
  regs h (tally n) (tally b) (tally a) z r

def pairs : Listing := [.take 4 3 1 1,.take 4 3 2 2,.put 5 false 0]

theorem pairRun (h : Head) (a : Nat) (z : Bits) (r : Bank) : ∀ n b,
    Runs pairs (state h n b a z r) (3*n+2) (state h 0 (b+half n) a z r)
  | 0,b => Runs.grow (pull4 (show At pairs 0 (.take 4 3 1 1) from rfl)
      h.x h.y h.tape h.level [] (tally b::tally a::z::r) : Runs pairs
      (state h 0 b a z r) 1 (state h 0 b a z r)) (by decide)
  | 1,b => by
    apply Runs.grow (n:=2) _ (by decide)
    exact (pull4 (show At pairs 0 (.take 4 3 1 1) from rfl)
      h.x h.y h.tape h.level (tally 1) (tally b::tally a::z::r)).join
      (pull4 (show At pairs 1 (.take 4 3 2 2) from rfl)
      h.x h.y h.tape h.level [] (tally b::tally a::z::r))
  | n+2,b => by
    rw [half,Nat.add_succ b,← Nat.succ_add b]
    apply Runs.grow (n:=3+(3*n+2))
    · exact (((pull4 (show At pairs 0 (.take 4 3 1 1) from rfl)
        h.x h.y h.tape h.level (tally (n+2)) (tally b::tally a::z::r)).join
        (pull4 (show At pairs 1 (.take 4 3 2 2) from rfl)
        h.x h.y h.tape h.level (tally (n+1)) (tally b::tally a::z::r))).join
        (push5 (show At pairs 2 (.put 5 false 0) from rfl)
        h.x h.y h.tape h.level (tally n) (tally b) (tally a::z::r))).join
        (pairRun h a z r n (b+1))
    rw [Nat.mul_add,Nat.add_comm 3, Nat.add_assoc, Nat.add_assoc (3*n) (3*2)]
    exact Nat.add_le_add_left (show 2+3 ≤ 3*2+2 from by decide) _
#print axioms pairRun
end SatReview.Gen.Hist.VM.DepthCalc

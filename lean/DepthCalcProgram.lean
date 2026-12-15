import DepthCalcLoop
namespace SatReview.Gen.Hist.VM.DepthCalc
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def result (s m : Nat) := findDepth (2^(s+1)) m m
theorem bound (s m : Nat) : result s m ≤ m :=
  Height.depth (powPos _) (depthScale _ _ (Nat.succ_pos s)) _

def program (s : Nat) := connect (connect (Aff.discard 4) (countDown (body s))) restore6
def time (s m : Nat) := 1+loopCost (charge s m) m+(2*m+1)

theorem exactDepth (h : Head) (z : Bits) (r : Bank) (s m : Nat) (p : 0 < m) :
    Runs (program s) (mem h m 0 z r) (time s m) (mem h (result s m) 0 z r) := by
  cases m with
  | zero => exact False.elim (Nat.lt_irrefl _ p)
  | succ n =>
    have u : Runs (Aff.discard 4) (mem h (n+1) 0 z r) 1 (state h n 0 0 z r) :=
      pull4 (show At (Aff.discard 4) 0 (.take 4 1 1 1) from rfl)
        h.x h.y h.tape h.level (tally (n+1)) ([]::[]::z::r)
    have v := runLoop h z r s (n+1) (n+1) n 0 (Nat.le_succ _) (Nat.le_refl _)
    have w := restore6Run h (result s (n+1)) 0 0 z r
    rw [Nat.zero_add] at v w
    exact (u.thenRun v).thenRun (Runs.grow w
      (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (bound s _)) 1))

def depthFee (s : Nat) : Cost (fun y => time s (Schedule.span y)) :=
  let one := Cost.fixed 1
  let f := (((Cost.fixed 3).mul spanCost).add (Cost.fixed 2)).add (spanCost.linear 2)
  let c := (one.add (f.mul (Cost.fixed (s+1)))).add one
  (one.add (c.loop spanCost)).add (spanCost.linear 2)

theorem positive (y : Bits) : 0 < Schedule.span y :=
  Nat.lt_of_lt_of_le (Nat.succ_pos _) (Nat.le_add_right _ _)

def calcDepth (s : Nat) : Calc (fun y => result s (Schedule.span y)) :=
  ⟨connect getSpan.listing (program s),_,getSpan.cost.add (depthFee s),
    spanCost.less (fun _ => bound s _),fun h z r =>
      (getSpan.run h z r).thenRun (exactDepth h z _ s _ (positive _))⟩
#print axioms bound
#print axioms exactDepth
#print axioms positive
end SatReview.Gen.Hist.VM.DepthCalc

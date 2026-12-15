import DepthCalcDivide
namespace SatReview.Gen.Hist.VM.DepthCalc
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def countDown (P : Listing) : Listing :=
  [Ins.take 4 (1+P.length+1) 1 1] ++ (P.map (relocate 1) ++ [Ins.take 5 0 0 0])

theorem stop (P : Listing) (h : Head) (a : Nat) (z : Bits) (r : Bank) :
    Runs (countDown P) (state h 0 0 a z r) 1 (state h 0 0 a z r) := by
  have e : (countDown P).length = 1+P.length+1 := by
    unfold countDown
    rw [lenCat,lenCat,mapLen]
    exact (Nat.add_assoc 1 P.length 1).symm
  unfold Runs
  rw [e]
  exact pull4 (show At (countDown P) 0 (.take 4 (1+P.length+1) 1 1) from rfl)
    h.x h.y h.tape h.level [] ([]::tally a::z::r)

theorem tick {P : Listing} {h : Head} {n a b c t m : Nat} {z : Bits} {r u : Bank}
    (f : Runs P (state h n 0 a z r) t (state h b 0 c z r))
    (g : Runs (countDown P) (state h b 0 c z r) m u) :
    Runs (countDown P) (state h (n+1) 0 a z r) (1+t+1+m) u := by
  have l := placed (countDown P)
  unfold countDown at l
  have w := placedParts (placedParts l).right
  have v := w.right
  rw [mapLen] at v
  have i := pull4 (show At (countDown P) 0 (.take 4 (1+P.length+1) 1 1) from rfl)
    h.x h.y h.tape h.level (tally (n+1)) ([]::tally a::z::r)
  have j := pull5 (show At (countDown P) (1+P.length) (.take 5 0 0 0) from v 0 _ rfl)
    h.x h.y h.tape h.level (tally b) [] (tally c::z::r)
  exact ((i.join (f.atPC (p:=1) w.left)).join j).join g

theorem runLoop (h : Head) (z : Bits) (r : Bank) (s m k n a : Nat) (l : n ≤ k) (u : k ≤ m) :
    Runs (countDown (body s)) (state h n 0 a z r) (loopCost (charge s m) k)
      (state h 0 0 (a+depth (s+1) n) z r) := by
  induction k generalizing n a with
  | zero =>
    rw [Nat.eq_zero_of_le_zero l,base]
    exact stop _ _ _ _ _
  | succ k ih =>
    rw [loopTick]
    cases n with
    | zero =>
      rw [base]
      exact Runs.grow (stop _ _ _ _ _) (Nat.le_trans
        (Nat.le_add_left _ _) (Nat.le_add_right _ _))
    | succ n =>
      rw [step,Nat.add_succ a,← Nat.succ_add a]
      exact tick (bodyRun h a z r m s n (Nat.le_trans l u))
        (ih _ (a+1) (Nat.le_trans (strict s n) (Nat.le_of_succ_le_succ l))
          (Nat.le_trans (Nat.le_succ _) u))
#print axioms stop
#print axioms tick
#print axioms runLoop
end SatReview.Gen.Hist.VM.DepthCalc

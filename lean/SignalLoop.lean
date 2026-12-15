import SignalBody
namespace SatReview.Gen.Hist.VM.Signal
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
variable {d e i k : Nat}
def cap (i k : Nat) := K (i+k+1)
theorem smaller (i : Nat) {k n : Nat} (l : k ≤ n) : cap i k ≤ cap i n :=
  Nat.succ_le_succ (Nat.mul_le_mul_left 2 (Nat.succ_le_succ (Nat.add_le_add_left l i)))
theorem walk (g s : Bits) (r : Bank) (l : k ≤ e) (p : cap i k ≤ d) :
    Forge.Walk d 4 body k (state e i 0 g (markers k s) r) (state e i k g s r) := by
  induction k generalizing s with
  | zero => exact Forge.Walk.nil _ _ _ _
  | succ k ih =>
    have b := Nat.le_trans (smaller i (Nat.le_succ k)) p
    have u : 2*(i+k+1) ≤ d := Nat.le_of_succ_le b
    have v : K (k+1+1) ≤ d := Nat.le_trans
      (Nat.succ_le_succ (Nat.mul_le_mul_left 2 (Nat.succ_le_succ (Nat.le_add_left (k+1) i)))) p
    rw [← markersSucc]
    exact (ih (true::s) (Nat.le_of_succ_le l) b).append (lap g s r l u v)
theorem loop (g : Bits) (r : Bank) (l : k ≤ e) (p : cap i k ≤ d) (m : k ≤ d) :
    Good d (each 4 body) (desk g i 1 [] (Roster.ticks k) r) (state e i k g [] r) :=
  Forge.Walk.exit [produced e i k g,digit (i+k),valKey (k+1),data (signals e i k)] [] r
    (walk g [false] r l p) m
#print axioms smaller
#print axioms walk
#print axioms loop
end SatReview.Gen.Hist.VM.Signal

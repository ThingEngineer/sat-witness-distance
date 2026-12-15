import ScheduleProduct
namespace SatReview.Gen.Hist.VM.Schedule
open Names Iso Aff Selector
def twiceCode := connect twice restore5
def twiceTime (n : Nat) := 3*n+1+(2*(2*n)+1)
def exponential := connect inc (cycle twiceCode)
def expTime (i : Nat) := 1+loopCost (twiceTime (2^i)) i

theorem doubleRun (h : Head) (s : Bits) (r : Bank) (n : Nat) :
    Runs twiceCode (mem h n 0 s r) (twiceTime n) (mem h (2*n) 0 s r) := by
  have t := twiceRun h n 0 0 s r
  have u := restore5Run h (2*n) 0 0 s r
  rw [Nat.zero_add] at t u
  exact t.thenRun u

theorem twiceMono {x y : Nat} (l : x ≤ y) : twiceTime x ≤ twiceTime y :=
  Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ l) _)
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ l)) _)

theorem twoPower (h : Head) (s : Bits) (r : Bank) (i k D : Nat) (e : i+k ≤ D) :
    Runs (cycle twiceCode) (mem h (2^k) 0 (counter i s) r)
      (loopCost (twiceTime (2^D)) i) (mem h (2^(i+k)) 0 s r) := by
  induction i generalizing k with
  | zero => rw [Nat.zero_add]; exact cycleEnd _ _ _ _ _ _
  | succ i ih =>
    rw [Nat.succ_add i k] at e
    have v := twiceMono (powMono (Nat.le_trans (Nat.le_add_left k (i+1)) (by
      rw [Nat.succ_add i k]; exact e)))
    have t := (doubleRun h (counter i s) r (2^k)).grow v
    rw [Nat.mul_comm 2,← Nat.pow_succ] at t
    rw [loopTick,Nat.succ_add i k]
    exact cycleStep t (ih (k+1) e)

theorem expRun (h : Head) (s : Bits) (r : Bank) (i : Nat) :
    Runs exponential (mem h 0 0 (counter i s) r) (expTime i) (mem h (2^i) 0 s r) :=
  (incRun h (counter i s) r 0).thenRun (twoPower h s r i 0 i (Nat.le_refl _))
#print axioms doubleRun
#print axioms twiceMono
#print axioms twoPower
#print axioms expRun
end SatReview.Gen.Hist.VM.Schedule

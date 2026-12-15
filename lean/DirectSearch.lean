import DirectLoop
namespace SatReview.Gen.Hist.VM.Direct
open Names Iso Aff Selector
def recover (y b : Bits) := hunt y (leading y) b (2^leading y)
def answer : RecoveryFn := fun _ _ => recover

def searchTime (x y b j t : Nat) := setup x y b j + (tick y*t + finishTime x y b j)

theorem searchRun (x y b : Bits) (j k : Nat) :
    Route code (sliced 0 x y b j (zeros (k+5)))
      (searchTime x.length y.length b.length j (2^leading y))
      (trialReturn code (k+6) j x (recover y b)) := by
  have a := fullWord (leading y)
  have l := Nat.le_trans (Nat.le_of_eq a.left) (leadingLe y)
  have z := loopRun x y b j k _ _ l rfl
  unfold returns at z
  rw [a.left,a.right] at z
  exact (setupRun x y b j k).join z

theorem untouched (y b z : Bits) (a : recover y b = .miss z) : b = z := by
  unfold recover at a
  generalize 2^leading y = i at a
  induction i with
  | zero => cases a; rfl
  | succ i ih =>
    rw [hunt] at a
    cases h : test y (word (leading y) i) with
    | false => rw [h,if_neg (by decide)] at a; exact ih a
    | true => rw [h,if_pos rfl] at a; cases a
#print axioms searchRun
#print axioms untouched
end SatReview.Gen.Hist.VM.Direct

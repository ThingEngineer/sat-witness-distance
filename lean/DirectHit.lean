import DirectMiss
namespace SatReview.Gen.Hist.VM.Direct
open Names Iso Aff Selector
def hitTime (x y b j t : Nat) :=
  2*t+1+(2*t+1)+(2*x+1)+(y+1)+(b+1)+(j+1)

theorem hitRun (x y b w : Bits) (j k : Nat) :
    Route code ⟨58,bank x y b (tally j) w (zeros k)⟩
      (hitTime x.length y.length b.length j w.length)
      (trialReturn code (k+6) j x (.hit w)) := by
  let u := rev (tally j) []
  let r := rev y []::rev b []::u::zeros (k+2)
  have a := move58 [] [] [] [] [] (rev x []) (rev y []) (rev b []) u w (zeros (k+1))
  have c := move61 [] [] (rev w []) ([]::[]::rev x []::r)
  have d := move64 w [] [] [] [] (rev x []) r
  have e := drain [w,x,[],[],[],[]] tag67 (rev y []) (rev b []::u::zeros (k+2))
  have f := drain [w,x,[],[],[],[],[]] tag68 (rev b []) (u::zeros (k+2))
  have g := drain [w,x,[],[],[],[],[],[]] tag69 (rev (tally j) []) (zeros (k+2))
  rw [revLen,List.length_nil,undo] at c d
  rw [revLen,List.length_nil] at e f g
  rw [tallyLen] at g
  exact ((((a.join c).join d).join e).join f).join g

def finishTime (x y b j : Nat) := hitTime x y b j y + missTime x y b j

theorem hitBound (x y b j : Nat) {t : Nat} (l : t ≤ y) :
    hitTime x y b j t ≤ finishTime x y b j := by
  have e := Nat.add_le_add_right (Nat.mul_le_mul_left 2 l) 1
  exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add e e) _) _) _) _)
    (Nat.le_add_right _ _)
#print axioms hitRun
#print axioms hitBound
end SatReview.Gen.Hist.VM.Direct

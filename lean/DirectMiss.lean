import DirectProbe
namespace SatReview.Gen.Hist.VM.Direct
open Names Iso Aff Selector
def missTime (x y b j : Nat) := y+1+(2*x+1)+(2*b+1)+(2*j+1)

theorem missRun (x y b : Bits) (j k : Nat) :
    Route code ⟨48,bank x y b (tally j) [] (zeros k)⟩ (missTime x.length y.length b.length j)
      (trialReturn code (k+6) j x (.miss b)) := by
  let u := rev (tally j) []
  have h := drain [[],[],[],[],[],rev x []] tag48 (rev y []) (rev b []::u::zeros (k+2))
  have a := move49 [] [] [] [] [] (rev x []) ([]::rev b []::u::zeros (k+2))
  have c := move52 x [] [] [] [] [] [] (rev b []) (u::zeros (k+2))
  have d := move55 x [] b [] [] [] [] [] (rev (tally j) []) (zeros (k+2))
  rw [revLen,List.length_nil] at h
  rw [revLen,List.length_nil,undo] at a c d
  rw [tallyLen] at d
  exact ((h.join a).join c).join d
#print axioms missRun
end SatReview.Gen.Hist.VM.Direct

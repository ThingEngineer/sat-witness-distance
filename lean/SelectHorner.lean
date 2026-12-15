import SelectRows
namespace SatReview.Gen.Hist.VM.Selector
open Names Iso Aff
def evalCode := connect bump (stages 8)
def rowCode := connect (connect (connect (connect (push 4 true) (stages 8)) evalCode)
  evalCode) (push 4 true)
def evalTime (u : Nat) := bumpTime u+stageTime u*8
def rowTime (u : Nat) := 1+stageTime u*8+evalTime u+evalTime u+1

theorem evalRun (h : Head) (r : Bank) (s k u : Nat) (a : Bits)
    (l : a.length ≤ k) (t : 2 ≤ k) (e : k+1+s*8 ≤ u) :
    Runs evalCode (work h a [] s 0 r) (evalTime u) (work h (horner s a) [] s 0 r) :=
  (bumpRun h r s k u a l t (Nat.le_trans (Nat.le_add_right _ _) e)).thenRun
    (stagesRun h r s (k+1) u _ 8 (plusSize l t) e)

theorem rowRun (h : Head) (r : Bank) (s u : Nat) (e : limit s ≤ u) :
    Runs rowCode (work h [] [] s 0 r) (rowTime u) (work h (rowBits s) [] s 0 r) := by
  have a := Nat.le_of_succ_le e
  have b : middle s ≤ u := Nat.le_of_succ_le (Nat.le_trans (Nat.le_add_right _ _) a)
  have c : depth s ≤ u := Nat.le_of_succ_le (Nat.le_trans (Nat.le_add_right _ _) b)
  have z := pushRun [h.x,h.y,h.tape,h.level] [] ([]::[]::[]::tally s::[]::r) true
  have i := stagesRun h r s 2 u [true] 8 (show 1 ≤ 2 by decide) c
  have j := evalRun h r s _ u _ (dimLen s) (Nat.le_add_right 2 _) b
  have k := evalRun h r s _ u _ (middleLen s) (middleTwo s) a
  have v := pushRun [h.x,h.y,h.tape,h.level] (term s) ([]::[]::[]::tally s::[]::r) true
  exact (((z.thenRun i).thenRun j).thenRun k).thenRun v
#print axioms evalRun
#print axioms rowRun
end SatReview.Gen.Hist.VM.Selector

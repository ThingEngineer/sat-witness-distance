import DividerTwinMarks
namespace SatReview.Gen.Hist.VM.Divider
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial
def deskD (g i z o u x y q s m b : Bits) : Bank :=
  [g,i,[],[],z,o,[],[],[],[],[],u,[],[],x,y,q,s,m,b]

theorem bothWalk (d : Nat) (g i z o u x y q s m b : Bits) (r : Bank)
    (j : Nat) (v : Bits) :
    Forge.Walk d 20 fillPair j (deskD g i z o u x y q s m b ++ (markers j v::r))
      (deskD g i z o u (markers j x) (markers j y) q s m b ++ (v::r)) := by
  induction j generalizing v with
  | zero => exact Forge.Walk.nil _ _ _ _
  | succ j ih =>
    rw [← markersSucc]
    exact (ih (true::v)).append (once (deskD g i z o u (markers j x) (markers j y) q s m b)
      v r (pairOnce d g i z o u (markers j x) (markers j y) q s m b v r))

def fill := CopyWidth ;; each 20 fillPair
theorem fillOk {d n : Nat} (h : n+1 ≤ d) (g i z o u x y q s b : Bits) (r : Bank) :
    let m := markers n [false]
    Good d fill (deskD g i z o u x y q s m b ++ ([]::r))
      (deskD g i z o u (markers n x) (markers n y) q s m b ++ ([]::r)) := by
  let m := markers n [false]
  have hm : m.length ≤ d := Nat.le_trans (Nat.le_of_eq (markersLen _ _)) h
  have a := CopyWidthOk g i z o u x y q s m b r hm
  exact a.next (Forge.Walk.exit (deskD g i z o u (markers n x) (markers n y) q s m b)
    [] r (bothWalk d g i z o u x y q s m b r n [false]) (Nat.le_of_succ_le h))
#print axioms bothWalk
#print axioms fillOk
end SatReview.Gen.Hist.VM.Divider

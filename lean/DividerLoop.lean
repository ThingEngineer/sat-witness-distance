import DividerAdvance
namespace SatReview.Gen.Hist.VM.Divider
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial
def rounds := each 21 cycleD
theorem walkD {a : Plan} {d : Nat} (h : Suitable a d) (j : Nat) (l : j ≤ widthD a)
    (g v : Bits) (r : Bank) :
    Forge.Walk d 21 cycleD j (stateD a 0 g ++ (markers j v::r))
      (stateD a j g ++ (v::r)) := by
  induction j generalizing v with
  | zero => exact Forge.Walk.nil _ _ _ _
  | succ j ih =>
    rw [← markersSucc]
    exact (ih (Nat.le_of_succ_le l) (true::v)).append
      (once (stateD a j g) v r (cycleOk h l g (v::r)))

def beginD (a : Plan) (g : Bits) (r : Bank) :=
  resting a.e a.i a.b a.n (zeros a.e (widthD a)) g [] (Trial.pack a.x.reverse [])
    (markers (widthD a) [false]::r)
def resultD (a : Plan) := divide (consts a.e) (widthD a) a.b a.x a.i
def traceD (a : Plan) := (divideLog (consts a.e) (widthD a) a.b a.x a.i).gates
def endD (a : Plan) (g : Bits) (r : Bank) :=
  resting a.e (resultD a).next a.b a.n (resultD a).value.snd (tape (traceD a) g)
    (Trial.pack (resultD a).value.fst []) [] ([]::r)

theorem roundsOk {a : Plan} {d : Nat} (h : Suitable a d) (g : Bits) (r : Bank) :
    Good d rounds (beginD a g r) (endD a g r) := by
  have b := Forge.Walk.exit (stateD a (widthD a) g) [] r
    (walkD h (widthD a) (Nat.le_refl _) g [false] r) h.width
  have spent : (inputD a).drop (widthD a) = [] := by
    rw [← h.busSize]
    exact consumed _
  have zeroEq : (part a 0).value.snd = zeros a.e (widthD a) := constantZero _ _
  rw [stateD,stateD,restAppend,restAppend,zeroEq,spent,fullLogEq,h.bus] at b
  exact b
#print axioms walkD
#print axioms roundsOk
end SatReview.Gen.Hist.VM.Divider

import TrialCost
namespace SatReview.Gen.Hist.VM.Divider
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial
structure Plan where
  e : Nat
  i : Nat
  n : Nat
  b : Nat
  x : Bus

def widthD (a : Plan) := a.n+1
def inputD (a : Plan) := a.x.reverse.take (widthD a)
def opD (a : Plan) := divStep (consts a.e) (widthD a) a.b (inputD a)
def initD (a : Plan) : Bus × Bus := ([], number (consts a.e) (widthD a) 0)
def part (a : Plan) (j : Nat) := steps (opD a) (initD a) j a.i
def recordD (a : Plan) (j : Nat) := (stepLog (p:=opD a) (x:=initD a) (n:=j)
  (divLog (consts a.e) (widthD a) a.b (inputD a)) a.i).gates

theorem fullLogEq (a : Plan) :
    recordD a (widthD a) = (divideLog (consts a.e) (widthD a) a.b a.x a.i).gates := rfl
theorem oneMore (a : Plan) (j : Nat) :
    recordD a (j+1) = recordD a j ++ (divLog (consts a.e) (widthD a) a.b
      (inputD a) j (part a j).value (part a j).next).gates := rfl
#print axioms fullLogEq
#print axioms oneMore
end SatReview.Gen.Hist.VM.Divider

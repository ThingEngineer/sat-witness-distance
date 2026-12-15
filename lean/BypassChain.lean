import BypassTransition
namespace SatReview.Gen.Hist.VM.Bypass
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial
def block := Prepare ;; wordCode true ;; Mid ;; wordCode false ;; Last ;; each 15 pickStep

def output (a : Request) (g : Bits) (r : Bank) :=
  staging (tape (tailLog (consts a.e) (widthB a) a.qb a.qt a.rank a.body a.i).gates g)
    (valKey (a.i+13*widthB a)) (keyBus a) (valKey (a.e+1)) (valKey (a.e+2)) []
    (Trial.pack (circuitB a).value.reverse []) [] [] [] ++ ([]::spare a (keyBus a) r)

theorem chain {a : Request} {d : Nat} (h : Enough a d) (g : Bits) (r : Bank) :
    Good d block (start a g r) (output a g r) := by
  have u := matchesCircuit a
  rw [output,← u.right.right,← u.right.left,← nextKey,traceB,tapeJoin,tapeJoin]
  exact (preOk h g r).next ((wordOk h.first g (spare a [] r)).next
    ((midOk h g r).next ((wordOk h.second (tape1 a g) (spare a (keyBus a) r)).next
    ((lastOk h g r).next ((pick a).exactPick h.last (tape2 a g)
      (valKey (a.e+1)) (valKey (a.e+2)) [] (spare a (keyBus a) r))))))
#print axioms chain
end SatReview.Gen.Hist.VM.Bypass

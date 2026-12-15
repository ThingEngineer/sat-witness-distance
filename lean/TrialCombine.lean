import TrialBound
namespace SatReview.Gen.Hist.VM.Trial
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start
def arithmetic (sub : Bool) := each 14 (oneDigit sub) ;; each 15 turn ;; each 15 pickStep
def passes (w : Nat) := markers w (false::markers w [false])

namespace Job
variable (a : Job)
def beginWord (g : Bits) (r : Bank) := a.entry g ++ (passes a.w::r)
def endWord (g : Bits) (r : Bank) :=
  a.pick.finish (tape a.records g) (valKey (a.e+1)) (valKey (a.e+2))
    (remaining a.v a.w) ++ ([]::r)

theorem arithmeticOk {d : Nat} (h : a.Room d) (k : K (a.i + 8*a.w) ≤ d)
    (g : Bits) (r : Bank) :
    Good d (arithmetic a.sub) (a.beginWord g r) (a.endWord g r) := by
  have f := a.exactWord h g (passes a.w::r)
  have u := a.align h g (markers a.w [false]) r
  have b := a.pick.exactPick (a.pickRoom h k) (tape a.records g) (valKey (a.e+1))
    (valKey (a.e+2)) (remaining a.v a.w) r
  rw [pickWidth] at b
  exact f.next (u.next b)
end Job
#print axioms Job.arithmeticOk
end SatReview.Gen.Hist.VM.Trial

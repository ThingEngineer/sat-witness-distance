import ForecastEval
namespace SatReview.Gen.Hist
open Names
-- Consume the owner sequence once. Offset j refers to the physical word.
def stream (a : Env) (cutAt : Nat) (z : Env) : Nat → Bus → Nat → Nat
  | _,[],acc => acc
  | j,x :: xs,acc => stream a cutAt z (j+1) xs (acc+slotLoss a cutAt (z j) x)

theorem streamExact (a : Env) (c : Nat) (z : Env) (j : Nat) (xs : Bus) (acc : Nat) :
    stream a c z j xs acc = acc +
    sumFirst (fun i => slotLoss a c (z (j+i)) (xs.getD i R)) xs.length := by
  induction xs generalizing j acc with
  | nil => rfl
  | cons x xs ih =>
    rw [stream,ih,List.length_cons,shiftSum,Nat.add_assoc]
    apply congrArg (fun v => acc + (slotLoss a c (z j) x + v))
    apply sumCongr
    intro i _
    rw [Nat.succ_add,Nat.add_succ]
    rfl

def compute : Forecast := fun d z t =>
  stream (scoreEnv d t) (cutoff d) (extend _ z) 0 (owners d) 0

theorem computeEq (d : Input) (z : Word (owners d).length) (t : Nat) :
    compute d z t = forecast d z t := by
  unfold compute forecast reducedLoss
  rw [streamExact,Nat.zero_add]
  apply sumCongr
  intro i _
  rw [Nat.zero_add]

variable {d : Input}
theorem computeCorrect (o : LayoutOK d) (z : Word (owners d).length) (t : Nat) :
    predicts d z t (compute d z t) := by
  rw [computeEq]
  exact forecastCorrect o z t

theorem computedError (o : LayoutOK d) (z v : Word (owners d).length)
    (h : Sat (formula d) v) :
    Near (2*ham z v) (compute d z (rankOf d v % 2^d.r)) (errorCap d) :=
  residueError o v h (computeCorrect o z _)

#print axioms streamExact
#print axioms computeEq
#print axioms computeCorrect
#print axioms computedError
end SatReview.Gen.Hist

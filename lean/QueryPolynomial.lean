import QueryReached
namespace SatReview.Gen.Hist.VM.Query
open Names Iso Aff Selector Schedule
open Iso.Budget
variable {S N T : Nat → Nat}
def encodingFee (s : Budget S) : Budget (fun i => encodeTime (S i)) :=
  let f := timesK 3 s
  ((f.add (fixed 1)).add f).add ((timesK 2 s).add f)

def invokingFee (p : Params) (s : Budget S) (n : Budget N) (t : Budget T) :
    Budget (fun i => invokeTime p (S i) (N i) (T i)) :=
  let u := charges s n (fuelExpr p)
  let k := charges s n (countExpr p)
  let a := timesK 2 k.fst
  let b := ((k.snd.add a).add (u.snd.add a)).add (s.add (fixed 1))
  b.add ((batchPolynomial s u.fst k.fst).add ((t.add (fixed 1)).add (u.fst.add (fixed 1))))

def stageFee (p : Params) (s : Budget S) (n : Budget N) (t : Budget T) :
    Budget (fun i => stageTime p (S i) (N i) (T i)) :=
  let w := timesK 2 t
  let first := (w.add w).add ((timesK 3 n).add (timesK 2 n))
  let a := charges s n (needExpr p)
  let z := a.snd.add ((((fixed 5).mul a.fst).add (fixed 0)).add (fixed 5))
  let b := z.add ((fixed 2).add (invokingFee p s n t))
  let l := s.add (fixed 1)
  first.add ((encodingFee s).add (b.add (l.add (l.add (n.add (fixed 1))))))

theorem stagePaid (p : Params) (s : Budget S) (n : Budget N) (t : Budget T) (i : Nat) :
    stageTime p (S i) (N i) (T i) ≤ (stageFee p s n t).clock.bound i :=
  (stageFee p s n t).covers i
#print axioms stagePaid
end SatReview.Gen.Hist.VM.Query

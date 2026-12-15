import QueryEntry
namespace SatReview.Gen.Hist.VM.Query
open Names Iso Aff Selector Schedule
-- Run the existing simulator and dispose of the padding and fuel tally.
def discharge := connect (empty 3) (empty 4)
def released (x w : Bits) (n : Nat) (r : Bank) : Bank :=
  []::[]::[]::[]::[]::[]::w::rev x []::[]::tally n::r

theorem releaseRun (x b w : Bits) (n u : Nat) (r : Bank) :
    Runs discharge (batchState 0 x b u 0 w (tally n::r)).data (b.length+1+(u+1))
      (released x w n r) := by
  have t := emptyRun [[],[],[],[]] (tally u) ([]::w::rev x []::[]::tally n::r)
  rw [tallyLen] at t
  exact (emptyRun [[],[],[]] b _).thenRun t

def invoke (p : Params) (ops : Code) :=
  connect (prepare p) (connect (batchCode ops) discharge)

def invokeTime (p : Params) (s n t : Nat) :=
  let u := evalAt s n (fuelExpr p)
  let k := evalAt s n (countExpr p)
  readyTime p s n + (batchTime s u k + (t+1+(u+1)))

def replies (p : Params) (ops : Code) (x b : Bits) (n : Nat) :=
  recorded ops x (evalAt x.length n (fuelExpr p)) (evalAt x.length n (countExpr p)) b []

theorem invokeRun (p : Params) (ops : Code) (x b : Bits) (n : Nat) (r : Bank)
    (e : evalAt x.length n (needExpr p) ≤ b.length) :
    Runs (invoke p ops) (measured x b n r) (invokeTime p x.length n b.length)
      (released x (replies p ops x b n) n r) := by
  let u := evalAt x.length n (fuelExpr p)
  let k := evalAt x.length n (countExpr p)
  let w := replies p ops x b n
  have z : Runs (batchCode ops) (ready x b n u k r) (batchTime x.length u k)
      (batchState 0 x (b.drop (k*u)) u 0 w (tally n::r)).data :=
    batchRun ops x b u k [] (tally n::r) e
  have a := (releaseRun x (b.drop (k*u)) w n u r).grow
    (Nat.add_le_add_right (Nat.succ_le_succ (dropAtMost b (k*u))) (u+1))
  exact (readyRun p x b n r).thenRun (z.thenRun a)
#print axioms releaseRun
#print axioms invokeRun
end SatReview.Gen.Hist.VM.Query

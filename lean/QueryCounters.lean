import QueryEnough
namespace SatReview.Gen.Hist.VM.Query
open Names Iso Aff Selector Schedule
-- Use register 2 to park the sample count during fuel evaluation.
def setCounters (p : Params) :=
  connect (connect (program (countExpr p)) (transfer 4 2))
    (connect (program (fuelExpr p)) (transfer 2 5))
def counterTime (p : Params) (s n : Nat) :=
  let k := evalAt s n (countExpr p)
  effort s n (countExpr p) + (2*k+1) + (effort s n (fuelExpr p) + (2*k+1))

def measured (x b : Bits) (n : Nat) (r : Bank) :=
  measuredBank [] b (rev x []) x.length (tally n::r)
def armed (x b : Bits) (n u k : Nat) (r : Bank) : Bank :=
  []::[]::[]::b::tally u::tally k::[]::rev x []::tally x.length::tally n::r

theorem setRun (p : Params) (x b : Bits) (n : Nat) (r : Bank) :
    Runs (setCounters p) (measured x b n r) (counterTime p x.length n)
      (armed x b n (evalAt x.length n (fuelExpr p)) (evalAt x.length n (countExpr p)) r) := by
  let s := x.length
  let k := evalAt s n (countExpr p)
  let u := evalAt s n (fuelExpr p)
  let z := rev x []
  let t := []::z::tally s::tally n::r
  have a := compute (countExpr p) ⟨[],[],[],b⟩ s n z r
  have c := transferRun (i:=4) (j:=2) (fun X Y => []::[]::Y::b::X::[]::t)
    (fun Y => ⟨[[],[],Y,b],[]::t,rfl,fun _ => rfl⟩)
    (fun X => ⟨[[],[]],b::X::[]::t,rfl,fun _ => rfl⟩) (tally k) []
  rw [tallyLen,tallyRev] at c
  have d := compute (fuelExpr p) ⟨[],[],tally k,b⟩ s n z r
  have f := transferRun (i:=2) (j:=5) (fun X Y => []::[]::X::b::tally u::Y::t)
    (fun Y => ⟨[[],[]],b::tally u::Y::t,rfl,fun _ => rfl⟩)
    (fun X => ⟨[[],[],X,b,tally u],t,rfl,fun _ => rfl⟩) (tally k) []
  rw [tallyLen,tallyRev] at f
  exact (a.thenRun c).thenRun (d.thenRun f)
#print axioms setRun
end SatReview.Gen.Hist.VM.Query

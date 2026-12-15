import CookPrepare
namespace SatReview.Gen.Hist.VM.Cook
open Names Iso Aff Selector
def payload (p : Tableau.Spec) (x : Bits) := Numbered.body (Clauses.rows p x)
def outputSize (p : Tableau.Spec) := Budget.size.add (clockBudget (Cook.fee p).clock)

theorem produced (p : Tableau.Spec) (x : Bits) :
    (payload p x).length ≤ (outputSize p).clock.bound x.length := by
  have z := routeMass (emitted p x)
  have e : VM.mass (x::VM.zeros 10) = x.length := by rw [VM.mass,massZeros,Nat.add_zero]
  have a : VM.mass (EmitSAT.finishBank p x []) ≤ VM.mass (x::VM.zeros 10) +
      (Cook.fee p).clock.bound x.length := z
  rw [e] at a
  exact Nat.le_trans (Nat.le_add_right (payload p x).length
    (VM.mass [Tableau.stem x,[],[],[],[],[],[],tally x.length,[],[]]))
    (Nat.le_trans a ((outputSize p).covers _))

def clean := connect (Query.empty 1) (Query.empty 8)
def cleanFee := (stemFee.add (Budget.fixed 1)).add (Budget.size.add (Budget.fixed 1))
theorem cleaned (p : Tableau.Spec) (x : Bits) :
    Runs Cook.clean (EmitSAT.finishBank p x []) (cleanFee.clock.bound x.length)
      (payload p x::VM.zeros 10) := by
  let y := payload p x
  have a := Query.emptyRun [y] (Tableau.stem x) [[],[],[],[],[],[],tally x.length,[],[]]
  have b := Query.emptyRun [y,[],[],[],[],[],[],[]] (tally x.length) [[],[]]
  rw [← UnaryCalc.stemLength] at a
  rw [tallyLen] at b
  exact Runs.grow (a.thenRun b) (cleanFee.covers _)

def seal := connect prefixCode (Aff.push 0 true)
theorem sealed (x : Bits) :
    Runs seal (x::VM.zeros 10) (prefixFee.clock.bound x.length+1)
      (unary (x.length+1) x::[]::[]::[]::[]::[]::[]::[]::tally x.length::[]::[]::[]) :=
  (prefixRun x [[],[]]).thenRun
    (pushRun [] (Tableau.stem x) [[],[],[],[],[],[],[],tally x.length,[],[]] true)
#print axioms produced
#print axioms cleaned
#print axioms sealed
end SatReview.Gen.Hist.VM.Cook

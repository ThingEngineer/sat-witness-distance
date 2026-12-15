import CookHeader
namespace SatReview.Gen.Hist.VM.Cook
open Names Iso Aff Selector
def shift := connect (Query.transfer 0 2) (Query.transfer 2 1)
theorem slide (x : Bits) (r : Bank) :
    Runs Cook.shift (x::[]::[]::r) (2*x.length+1+(2*x.length+1)) ([]::x::[]::r) := by
  have a := Query.transferRun (i:=0) (j:=2) (fun u v => u::[]::v::r)
    (fun v => ⟨[],[]::v::r,rfl,fun _ => rfl⟩)
    (fun u => ⟨[u,[]],r,rfl,fun _ => rfl⟩) x []
  have b := Query.transferRun (i:=2) (j:=1) (fun u v => []::v::u::r)
    (fun v => ⟨[[],v],r,rfl,fun _ => rfl⟩)
    (fun u => ⟨[[]],u::r,rfl,fun _ => rfl⟩) (rev x []) []
  rw [undo,revLen,List.length_nil,Nat.add_zero] at b
  exact a.thenRun b

def stemFee := (Budget.size.add (Budget.fixed 1)).add Budget.size
def prepareFee :=
  let s := ((Budget.fixed 2).mul stemFee).add (Budget.fixed 1)
  (clockBudget prefixFee.clock).add (s.add s)
def prepare := connect prefixCode Cook.shift
theorem prepared (x : Bits) :
    Runs Cook.prepare (x::VM.zeros 10) (prepareFee.clock.bound x.length)
      (EmitSAT.initialBank x []) := by
  have u := slide (Tableau.stem x) [[],[],[],[],[],tally x.length,[],[]]
  rw [← UnaryCalc.stemLength] at u
  exact Runs.grow ((prefixRun x [[],[]]).thenRun u) (prepareFee.covers _)

def emit (p : Tableau.Spec) := connect Cook.prepare (EmitSAT.program p).code
def fee (p : Tableau.Spec) :=
  (clockBudget prepareFee.clock).add (clockBudget (EmitSAT.program p).fee.clock)
theorem emitted (p : Tableau.Spec) (x : Bits) :
    Runs (Cook.emit p) (x::VM.zeros 10) ((Cook.fee p).clock.bound x.length)
      (EmitSAT.finishBank p x []) :=
  Runs.grow ((prepared x).thenRun (EmitSAT.exactBody p x [])) ((Cook.fee p).covers _)
#print axioms slide
#print axioms prepared
#print axioms emitted
end SatReview.Gen.Hist.VM.Cook

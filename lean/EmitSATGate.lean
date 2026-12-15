import EmitSATMove
namespace SatReview.Gen.Hist.VM.EmitSAT
open Names Iso Aff Selector Schedule SatReview.Gen.Hist.VM.UnaryCalc
def lane (p : Tableau.Spec) (i : Nat) (d : Bool) (a : Args) :=
  Clauses.batch (fun k => Clauses.move a.t i d k (Tableau.feed d k (p.code.get? i)))
    (Tableau.cells p a.x)

theorem splitLane (p : Tableau.Spec) (i : Nat) (d : Bool) (a : Args) :
    Clauses.batch (fun k => Clauses.move a.t i d (k+1) (Tableau.feed d (k+1) (p.code.get? i)))
      (Tableau.cells p a.x-1) ++
    Clauses.move a.t i d 0 (Tableau.feed d 0 (p.code.get? i)) = lane p i d a :=
  EmitSAT.split p a.x (fun k => Clauses.move a.t i d k (Tableau.feed d k (p.code.get? i)))

def printLane (p : Tableau.Spec) (i : Nat) (d : Bool) : Prints (lane p i d) :=
  let l := BatchPrint.batch false (EmitSAT.pred (UnaryCalc.cells p)) (offset i d (p.code.get? i))
  (UnaryCalc.join l (origin i d (p.code.get? i))).cast
    (fun a z => congrArg (fun rs => UnaryCalc.stream rs z) (splitLane p i d a))

def instruction (p : Tableau.Spec) (i : Nat) :
    Prints (fun a => Clauses.jump p.code a.t i ++ Clauses.copy p.code (Tableau.cells p a.x) a.t i) :=
  UnaryCalc.join (jump p.code i) (UnaryCalc.join (printLane p i false) (printLane p i true))

def transition (p : Tableau.Spec) :
    Prints (fun a => Clauses.update p.code (Tableau.cells p a.x) a.t) :=
  let edge := fun b => pin (cellKey timeIndex.succ b (UnaryCalc.cells p) none)
  UnaryCalc.join (EmitSAT.fixed (instruction p) (p.code.length+1))
    (UnaryCalc.join (edge false) (edge true))
#print axioms splitLane
end SatReview.Gen.Hist.VM.EmitSAT

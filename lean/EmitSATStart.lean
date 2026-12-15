import EmitSATAccess
namespace SatReview.Gen.Hist.VM.EmitSAT
open Names Iso Aff Selector Schedule SatReview.Gen.Hist.VM.UnaryCalc
def zero := Expr.const 0
def options {i : Args → Nat} (k : Expr i) : Prints (fun a => Clauses.optionsAt (i a)) :=
  let v := cellKey EmitSAT.zero false k none
  UnaryCalc.join (pick v (cellKey EmitSAT.zero false k (some false))
    (cellKey EmitSAT.zero false k (some true)))
    (imply v (cellKey EmitSAT.zero false k.succ none))

def start (p : Tableau.Spec) : Prints (fun a => Clauses.start p a.x) :=
  let n := UnaryCalc.bound p.limit
  let t := UnaryCalc.bound p.time
  let r := BatchPrint.batch false (UnaryCalc.cells p).succ
    (pin (cellKey EmitSAT.zero true cellIndex none))
  let l := BatchPrint.batch false stemSize (pin symbolKey)
  let choices := BatchPrint.batch false n (options (stemSize.add cellIndex))
  let rest := BatchPrint.batch false t.succ
    (pin (cellKey EmitSAT.zero false ((stemSize.add n).add cellIndex) none))
  UnaryCalc.join (pin (ctrl EmitSAT.zero (Expr.const (Tableau.pc p.code 0))))
    (UnaryCalc.join r (UnaryCalc.join l (UnaryCalc.join choices rest)))

theorem startRun (p : Tableau.Spec) (a : Args) (z s : Bits) (r : Bank) :
    Runs (EmitSAT.start p).code (bank a z 0 s r) ((EmitSAT.start p).time a)
      (bank a (UnaryCalc.stream (Clauses.start p a.x) z) 0 s r) :=
  (EmitSAT.start p).run a z s r
#print axioms startRun
end SatReview.Gen.Hist.VM.EmitSAT

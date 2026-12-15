import UnaryCalcExpr
namespace SatReview.Gen.Hist.VM.UnaryCalc
open Names Iso Aff Selector Schedule
def sourceSize : Fee (fun a => a.x.length) :=
  ⟨Budget.size.clock,fun _ d l => Nat.le_trans l.left (Budget.size.covers d)⟩
def stepSize : Fee (fun a => a.t) :=
  ⟨Budget.size.clock,fun _ d l => Nat.le_trans l.right.left (Budget.size.covers d)⟩
def cellSize : Fee (fun a => a.i) :=
  ⟨Budget.size.clock,fun _ d l => Nat.le_trans l.right.right (Budget.size.covers d)⟩
def source : Expr (fun a => a.x.length) :=
  ⟨Schedule.read 0,_,sourceSize.readFee,sourceSize,fun a z s r =>
    Schedule.readRun (UnaryCalc.head a z) s [] (tally a.t::tally a.i::r) a.x.length⟩
def timeIndex : Expr (fun a => a.t) :=
  ⟨Schedule.read 1,_,stepSize.readFee,stepSize,fun a z s r =>
    Schedule.readRun (UnaryCalc.head a z) s [tally a.x.length] (tally a.i::r) a.t⟩
def cellIndex : Expr (fun a => a.i) :=
  ⟨Schedule.read 2,_,cellSize.readFee,cellSize,fun a z s r =>
    Schedule.readRun (UnaryCalc.head a z) s [tally a.x.length,tally a.t] r a.i⟩

variable {f g : Args → Nat}
def Expr.succ (u : Expr f) := u.add (Expr.const 1)
def Expr.pair (u : Expr f) (v : Expr g) : Expr (fun a => Numbered.pair (f a) (g a)) :=
  ((u.add v).mul (u.add v)).add u

def bound (b : Clock) : Expr (fun a => b.bound a.x.length) :=
  (Expr.const b.factor).mul (source.succ.pow b.power)

theorem stemLength (x : Bits) : x.length+1+x.length = (Tableau.stem x).length :=
  (unarySize x.length x).symm
def stemSize : Expr (fun a => (Tableau.stem a.x).length) :=
  (source.succ.add source).cast (fun a => stemLength a.x)
def cells (p : Tableau.Spec) : Expr (fun a => Tableau.cells p a.x) :=
  (stemSize.add (bound p.limit)).add (bound p.time)
#print axioms stemLength
end SatReview.Gen.Hist.VM.UnaryCalc

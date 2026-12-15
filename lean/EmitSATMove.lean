import EmitSATRange
namespace SatReview.Gen.Hist.VM.EmitSAT
open Names Iso Aff Selector Schedule SatReview.Gen.Hist.VM.UnaryCalc
def letters {f : Tableau.Letter → Args → Clauses.Rows} (w : ∀ v, Prints (f v)) :
    Prints (fun a => Clauses.letters (fun v => f v a)) :=
  UnaryCalc.join (w none) (UnaryCalc.join (w (some false)) (w (some true)))

def jump (c : Code) (i : Nat) : Prints (fun a => Clauses.jump c a.t i) :=
  letters (f:=fun b a =>
    [.fire (.ctrl a.t i) (.cell a.t (Tableau.port (c.get? i)) 0 b)
      (.ctrl (a.t+1) (Tableau.target c i b (c.get? i)))])
    (fun b => fire (ctrl timeIndex (Expr.const i))
      (cellKey timeIndex (Tableau.port (c.get? i)) EmitSAT.zero b)
      (ctrl timeIndex.succ (Expr.const (Tableau.target c i b (c.get? i)))))

def fetch (i : Nat) (d : Bool) {k j : Args → Nat} (u : Expr k) (v : Expr j) :
    Prints (fun a => Clauses.move a.t i d (k a) (.read (j a))) :=
  letters (f:=fun b a =>
    [.fire (.ctrl a.t i) (.cell a.t d (j a) b) (.cell (a.t+1) d (k a) b)])
    (fun b => fire (ctrl timeIndex (Expr.const i)) (cellKey timeIndex d v b)
      (cellKey timeIndex.succ d u b))
def first (i : Nat) (d : Bool) (v : Bool) :
    Prints (fun a => Clauses.move a.t i d 0 (.literal v)) :=
  imply (ctrl timeIndex (Expr.const i)) (cellKey timeIndex.succ d EmitSAT.zero (some v))

def offset (i : Nat) (d : Bool) (op : Option Op) :
    Prints (fun a => Clauses.move a.t i d (a.i+1) (Tableau.feed d (a.i+1) op)) := by
  let keep := EmitSAT.fetch i d cellIndex.succ cellIndex.succ
  cases op with
  | none => exact keep
  | some op =>
    cases op with
    | push b v j =>
      cases b <;> cases d
      · exact EmitSAT.fetch i false cellIndex.succ cellIndex
      · exact keep
      · exact keep
      exact EmitSAT.fetch i true cellIndex.succ cellIndex
    | pop b =>
      cases b <;> cases d
      · exact EmitSAT.fetch i false cellIndex.succ cellIndex.succ.succ
      · exact keep
      · exact keep
      exact EmitSAT.fetch i true cellIndex.succ cellIndex.succ.succ
    | stop => exact keep
    | toss => exact keep

def origin (i : Nat) (d : Bool) (op : Option Op) :
    Prints (fun a => Clauses.move a.t i d 0 (Tableau.feed d 0 op)) := by
  cases Tableau.feed d 0 op with
  | literal v => exact EmitSAT.first i d v
  | read k => exact EmitSAT.fetch i d EmitSAT.zero (Expr.const k)

theorem jumpRun (c : Code) (i : Nat) (a : Args) (z s : Bits) (r : Bank) :
    Runs (jump c i).code (bank a z 0 s r) ((jump c i).time a)
      (bank a (UnaryCalc.stream (Clauses.jump c a.t i) z) 0 s r) :=
  (jump c i).run a z s r
#print axioms jumpRun
end SatReview.Gen.Hist.VM.EmitSAT

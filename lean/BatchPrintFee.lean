import BatchPrintLoop
namespace SatReview.Gen.Hist.VM.BatchPrint
open Names Iso Aff Selector Schedule SatReview.Gen.Hist.VM.UnaryCalc
variable {f : Args → Clauses.Rows} {n : Args → Nat}
def adjusted (b : Bool) (u : Fee n) : Fee (fun a => n (atIndex a b 0)) :=
  ⟨u.clock,fun a d h => u.pays _ d (by
    cases b with
    | true => exact ⟨h.left,Nat.zero_le _,h.right.right⟩
    | false => exact ⟨h.left,h.right.left,Nat.zero_le _⟩)⟩

def range (a : Args) (k : Nat) := a.x.length+a.t+a.i+k
def limit (w : Prints f) (a : Args) (k : Nat) := w.fee.clock.bound (BatchPrint.range a k)

theorem limitOk (w : Prints f) (a : Args) (b : Bool) (k j : Nat) (l : j < k) :
    w.time (atIndex a b j) ≤ BatchPrint.limit w a k := by
  have x : a.x.length ≤ BatchPrint.range a k := Nat.le_trans
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) (Nat.le_add_right _ _)
  have m : j ≤ BatchPrint.range a k := Nat.le_trans (Nat.le_of_lt l) (Nat.le_add_left _ _)
  apply w.fee.pays
  cases b with
  | false => exact ⟨x,Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _)
      (Nat.le_add_right _ _)) (Nat.le_add_right _ _),m⟩
  | true => exact ⟨x,m,Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)⟩

def limitFee (w : Prints f) (u : Fee n) : Fee (fun a => BatchPrint.limit w a (n a)) :=
  let h := ((UnaryCalc.sourceSize.add stepSize).add cellSize).add u
  (Fee.fixed w.fee.clock.factor).mul ((h.add (Fee.fixed 1)).pow w.fee.clock.power)

def cost (b : Bool) (e : Expr n) (w : Prints f) (a : Args) :=
  let k := n (atIndex a b 0)
  storeTime (idx a b) + e.time (atIndex a b 0) + Schedule.saveTime k +
    loopCost (BatchPrint.limit w a k+1) k + (k+1) + loopCost 1 (idx a b)

def price (b : Bool) (e : Expr n) (w : Prints f) : Fee (BatchPrint.cost b e w) :=
  let u := indexFee b
  let k := adjusted b e.size
  let one := Fee.fixed 1
  let start := ((u.linear 2).add u.stashFee).add (adjusted b e.cost)
  let main := (start.add k.stashFee).add (((limitFee w k).add one).loop k)
  (main.add (k.add one)).add (one.loop u)
#print axioms limitOk
end SatReview.Gen.Hist.VM.BatchPrint

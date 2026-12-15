import BatchPrintRestore
namespace SatReview.Gen.Hist.VM.BatchPrint
open Names Iso Aff Selector Schedule SatReview.Gen.Hist.VM.UnaryCalc
variable {f : Args → Clauses.Rows}
def seqRows (a : Args) (b : Bool) (f : Args → Clauses.Rows) :=
  Clauses.batch (fun k => f (atIndex a b k))
def upto (a : Args) (b : Bool) (f : Args → Clauses.Rows) (z : Bits) (j : Nat) :=
  UnaryCalc.stream (seqRows a b f j) z
def loop (b : Bool) (w : Prints f) := Schedule.cycle (connect w.code (Aff.push (reg b) false))

theorem clocked (a : Args) (b : Bool) (w : Prints f) (z s : Bits) (r : Bank) (n B : Nat)
    (bound : ∀ k, k < n → w.time (atIndex a b k) ≤ B) (u j : Nat) (e : j+u = n) :
    Runs (BatchPrint.loop b w)
      (bank (atIndex a b j) (upto a b f z j) 0 (Schedule.counter u s) r)
      (loopCost (B+1) u)
      (bank (atIndex a b n) (upto a b f z n) 0 s r) := by
  induction u generalizing j with
  | zero =>
    rw [← e,Nat.add_zero]
    exact cycleEnd _ (UnaryCalc.head (atIndex a b j) (upto a b f z j))
      [] [] s (fields (atIndex a b j) r)
  | succ u ih =>
    let p := atIndex a b j
    let q := atIndex a b (j+1)
    let t := Schedule.counter u s
    let y := upto a b f z j
    have l : j < n := by rw [← e,Nat.add_succ]; exact Nat.succ_le_succ (Nat.le_add_right _ _)
    have a1 := Runs.grow (w.run p y t r) (bound j l)
    have a2 : UnaryCalc.stream (f p) y = upto a b f z (j+1) := (UnaryCalc.append _ _ _).symm
    rw [a2] at a1
    have h := a1.thenRun (bump a b _ t r j)
    have k : j+1+u = n := by rw [Nat.add_right_comm]; exact e
    rw [loopTick]
    exact Schedule.cycleStep (h:=UnaryCalc.head p y)
      (h':=UnaryCalc.head q (upto a b f z (j+1))) (a:=[]) (b:=[]) (c:=[]) (d:=[])
      (s:=t) (r:=fields p r) (u:=fields q r) h (ih _ k)
#print axioms clocked
end SatReview.Gen.Hist.VM.BatchPrint

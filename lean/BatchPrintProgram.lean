import BatchPrintFee
namespace SatReview.Gen.Hist.VM.BatchPrint
open Names Iso Aff Selector Schedule SatReview.Gen.Hist.VM.UnaryCalc
variable {f : Args → Clauses.Rows} {n : Args → Nat}
def code (b : Bool) (e : Expr n) (w : Prints f) :=
  let pre := connect (connect (store b) e.listing) Schedule.saveCount
  connect (connect (connect pre (BatchPrint.loop b w)) (Query.empty (reg b))) (restore b)

theorem run (b : Bool) (e : Expr n) (w : Prints f) (a : Args) (z s : Bits) (r : Bank) :
    Runs (BatchPrint.code b e w) (bank a z 0 s r) (BatchPrint.cost b e w a)
      (bank a (upto a b f z (n (atIndex a b 0))) 0 s r) := by
  let k := n (atIndex a b 0)
  let t := Schedule.counter (idx a b) s
  let m := atIndex a b 0
  have u := (storeRun a b z s r).thenRun (e.run m z t r)
  have v := u.thenRun (saveCountRun (UnaryCalc.head m z) k t (fields m r))
  have l := clocked a b w z t r k _ (limitOk w a b k) k 0 (Nat.zero_add k)
  have p := (v.thenRun l).thenRun (BatchPrint.clear a b _ t r k)
  exact p.thenRun (restoreRun a b _ s r)

def batch (b : Bool) (e : Expr n) (w : Prints f) :
    Prints (fun a => seqRows a b f (n (atIndex a b 0))) :=
  ⟨BatchPrint.code b e w,_,BatchPrint.price b e w,BatchPrint.run b e w⟩
#print axioms run
end SatReview.Gen.Hist.VM.BatchPrint

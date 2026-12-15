import BatchPrintSave
namespace SatReview.Gen.Hist.VM.BatchPrint
open Names Iso Aff Selector Schedule SatReview.Gen.Hist.VM.UnaryCalc
def restore (b : Bool) := Schedule.cycle (Aff.push (reg b) false)
theorem reload (a : Args) (b : Bool) (z s : Bits) (r : Bank) (n j : Nat) :
    Runs (restore b) (bank (atIndex a b j) z 0 (Schedule.counter n s) r)
      (loopCost 1 n) (bank (atIndex a b (n+j)) z 0 s r) := by
  induction n generalizing j with
  | zero =>
    rw [Nat.zero_add]
    exact cycleEnd _ (UnaryCalc.head (atIndex a b j) z) [] [] s (fields (atIndex a b j) r)
  | succ n ih =>
    rw [loopTick,Nat.succ_add n j,← Nat.add_succ n j]
    exact Schedule.cycleStep (h:=UnaryCalc.head (atIndex a b j) z)
      (h':=UnaryCalc.head (atIndex a b (j+1)) z) (a:=[]) (b:=[]) (c:=[]) (d:=[])
      (s:=Schedule.counter n s) (r:=fields (atIndex a b j) r)
      (u:=fields (atIndex a b (j+1)) r)
      (bump a b z _ r j) (ih (j+1))

theorem restoreRun (a : Args) (b : Bool) (z s : Bits) (r : Bank) :
    Runs (restore b) (bank (atIndex a b 0) z 0 (Schedule.counter (idx a b) s) r)
      (loopCost 1 (idx a b)) (bank a z 0 s r) := by
  have u := reload a b z s r (idx a b) 0
  rw [Nat.add_zero,reset] at u
  exact u
#print axioms reload
#print axioms restoreRun
end SatReview.Gen.Hist.VM.BatchPrint

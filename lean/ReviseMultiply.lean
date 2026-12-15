import ReviseTally
namespace SatReview.Gen.Hist.VM.Revise
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def addBudget : Budget (fun d => addTime (d+d)) :=
  let w := Budget.size.add Budget.size
  let c := Budget.fixed 1
  ((((Budget.fixed 4).mul w).add (Budget.fixed 3)).add
    (((Budget.fixed 2).mul w).add c)).add (((Budget.fixed 2).mul (w.add c)).add c)
def fee : Budget (fun d => loopCost (addTime (d+d)+1) d) :=
  let c := Budget.fixed 1
  (((c.add (addBudget.add c)).add c).mul Budget.size).add c
def product : Piece := ⟨Selector.multiply,fee.clock⟩
theorem multiplyOk (a b : Bits) (n : Nat) (r : Bank) :
    Executes product (Revise.work a b n 0 r) (Revise.work a (times a n b) 0 n r) := by
  let x := Revise.work a b n 0 r
  let d := Flow.mass x
  have l : (tally n).length ≤ d := Flow.field (x:=x) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  rw [tallyLen] at l
  have g := multiplyRun ⟨[],[],[],[]⟩ a b n 0 r (d+d) d
    (Flow.field (x:=x) (.head _)) (Flow.field (x:=x) (.tail _ (.head _))) (Nat.add_le_add_left l d)
  exact g.grow (Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ l) 1) (fee.covers d))
def compute := Flow.join divider (Flow.join counter product)
def next (w n k : Nat) := k*(n/2^w)+n%2^w
theorem computeOk (w n k : Nat) (h : 2^w ≤ n) (r : Bank) :
    Executes Revise.compute (initial (Forge.binary n) w (Roster.ticks k::r))
      (Revise.work (Forge.binary (n/2^w)) (Forge.binary (Revise.next w n k)) 0 k ([]::r)) := by
  rw [Revise.next,← exactLimit]
  exact Flow.link (quotient w n h _) (Flow.link (count _ _ k r) (multiplyOk _ _ k _))
#print axioms multiplyOk
#print axioms computeOk
end SatReview.Gen.Hist.VM.Revise

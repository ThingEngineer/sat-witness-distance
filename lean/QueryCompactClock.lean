import QueryCompactStage
namespace SatReview.Gen.Hist.VM.Query
open Names Iso Aff Selector Schedule
open Iso.Budget
def expandFee {F : Nat → Nat} (f : Budget F) : Budget (fun s => expansionTime (F s)) :=
  let twice := (timesK 3 f).add (timesK 2 ((fixed 2).mul f))
  let d := (((fixed 1).add twice).add (fixed 1)).add (fixed 1)
  let a := ((((fixed 3).add (d.mul f)).add (fixed 1)).add (timesK 2 f)).add (fixed 1)
  let step := timesK 2 f
  ((((a.mul (fixed 3)).mul f).add (fixed 1))).add (step.add step)

theorem expansionOrder {a b : Nat} (h : a ≤ b) : expansionTime a ≤ expansionTime b := by
  have t := timesOrder h 2
  have v := Nat.succ_le_succ (Nat.succ_le_succ (Nat.add_le_add_left (twiceMono h) 1))
  have q := Nat.add_le_add_left (Nat.mul_le_mul v h) 3
  have e := Nat.succ_le_succ (Nat.add_le_add (Nat.succ_le_succ q) t)
  exact Nat.add_le_add (Nat.succ_le_succ (Nat.mul_le_mul (Nat.mul_le_mul_right 3 e) h))
    (Nat.add_le_add t t)

def compactFee (q : Chance) (m : Program) :=
  (expandFee (packetFee q m)).add (clockBudget (localFee q m).clock)

theorem compactBound {n : Nat} (g : CNF (n+1)) (q : Chance) (m : Program)
    (v : HistoryState) (sh : shrinking q (instanceAt q g) v)
    (b : Bits) (l : b.length ≤ blockWidthFor q m (instanceAt q g)) :
    let d := atStage (instanceAt q g) v
    compactTime (config q m) (restrictedPacket d).length (n+1) b.length ≤
      (compactFee q m).clock.bound (putCNF g []).length := by
  have a := (getScale (params q m)).size.pays (putCNF g [])
  rw [scaleExact] at a
  have u := Walsh.liftBoundAt (votePacket (fitsScale _ _) sh) a
  have v1 := expansionOrder (Nat.le_trans (Nat.le_succ _) u)
  exact Nat.le_trans (Nat.add_le_add v1 (localBound g q m v sh b l)) ((compactFee q m).covers _)
#print axioms expansionOrder
#print axioms compactBound
end SatReview.Gen.Hist.VM.Query

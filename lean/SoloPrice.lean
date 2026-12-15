import SoloPacket
namespace SatReview.Gen.Hist.VM.Solo
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def timeBudget : Budget time :=
  together (expandFee Budget.size)
    (together (together ((lin 3 1).add (Budget.fixed 1)) (lin 3 1)) (lin 2 1))
def cap := (Budget.fixed 46).mul ((Budget.size.add (Budget.fixed 1)).power 2)
def charge := applyBudget timeBudget.clock cap
def reader : Piece := ⟨readCode,charge.clock⟩
theorem fit (d : Input) (r : Bank) :
    (owners d).length ≤ (VM.pack (waiting (compact d) [] r)).length := by
  have t : (tally (owners d).length).length ≤ (VM.pack (waiting (compact d) [] r)).length :=
    Bypass.component (.tail _ (.head _))
  rw [tallyLen] at t
  exact t
theorem bound (d : Input) (r : Bank) :
    time (restrictedPacket d).length ≤ charge.clock.bound (VM.pack (waiting (compact d) [] r)).length := by
  let s := (VM.pack (waiting (compact d) [] r)).length
  have h : (owners d).length ≤ (s+1)^1 := by rw [Nat.pow_succ,Nat.pow_zero,Nat.one_mul]; exact Nat.le_trans (fit d r) (Nat.le_succ _)
  have k := restrictedPacketBound (Nat.zero_lt_succ s) h
  exact Nat.le_trans (timeBudget.covers _) (Nat.le_trans
    (monotoneClock timeBudget.clock (Nat.le_trans (Nat.le_succ _) k)) (charge.covers s))
theorem ready (d : Input) (r : Bank) :
    Active.RunsOn reader (waiting (compact d) [] r) (headBank (restrictedPacket d) r) :=
  (packet d r).grow (bound d r)
#print axioms fit
#print axioms bound
#print axioms ready
end SatReview.Gen.Hist.VM.Solo

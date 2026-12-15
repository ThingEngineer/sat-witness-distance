import GuardedFlag
namespace SatReview.Gen.Hist.VM.Guarded
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def skipFee : Budget (fun d => splitTime d + (d+1)) :=
  (((lin 4 1).add (lin 2 1)).add (lin 2 1)).add (Budget.size.add (Budget.fixed 1))
def skip : Piece := ⟨connect splitCode (empty 5),skipFee.clock⟩
theorem skipOk (h : Head) (t : Nat) (s : Bits) (v : HistoryState) (r : Bank) :
    Active.RunsOn Guarded.skip (Active.bank h t s v r)
      (Active.bank (replace h (h.tape.drop t)) t s v r) := by
  let a := Active.bank h t s v r
  let z := Schedule.inputs h.y (arena (Active.desk h.y v r))
  let d := (VM.pack a).length
  have l : (tally t).length ≤ d := Bypass.component (r:=a) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  rw [tallyLen] at l
  have j := Nat.succ_le_succ (Nat.mul_le_mul_left 2 l)
  have e : splitTime t ≤ splitTime d :=
    Nat.add_le_add (Nat.add_le_add (Nat.succ_le_succ (Nat.mul_le_mul_left 4 l)) j) j
  have u := splitRun h s z t
  have b := emptyRun [h.x,h.y,h.tape.drop t,h.level,tally t] (h.tape.take t) ([]::s::z)
  exact (u.thenRun b).grow (Nat.le_trans
    (Nat.add_le_add e (Nat.succ_le_succ (Nat.le_trans (takeAtMost _ _) l))) (skipFee.covers d))
#print axioms skipOk
end SatReview.Gen.Hist.VM.Guarded

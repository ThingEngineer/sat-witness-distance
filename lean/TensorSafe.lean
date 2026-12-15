import TensorOutput
namespace SatReview.Gen.Hist.VM.Tensor
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
theorem productSafe (x y : Aux) : Forward.safe (timesLog x y) := by
  unfold timesLog
  repeat
    apply Forward.seq (Forward.majSafe _ _ _ _)
    intro w
  exact Forward.majSafe _ _ _ _
theorem gridSafe (xs ys : Signals) : Forward.safe (pairsLog timesLog xs ys) := by
  unfold pairsLog
  apply Forward.seq
  · apply Forward.eachSafe
    exact fun x => Forward.eachSafe (productSafe x) ys
  exact fun _ => Forward.unit _
theorem axisSafe (xs : Signals) (bs : Axis) : Forward.safe (axisLog xs bs) := by
  induction bs generalizing xs with
  | nil => exact Forward.unit _
  | cons b bs ih =>
    cases bs with
    | nil => exact Forward.axisSafe xs b
    | cons a bs =>
      intro i
      let v := fixedTable (xs.take b.width) b i
      let w := axisRun (xs.drop b.width) (a::bs) v.next
      exact Forward.append (Forward.fixedSafe (xs.take b.width) b i)
        (Forward.append (ih (xs.drop b.width) v.next) (gridSafe v.value w.value w.next))
theorem terminalSafe (xs : Signals) (ps : Pairs) : Forward.safe (terminalsLog xs ps) := by
  induction ps generalizing xs with
  | nil => exact Forward.unit _
  | cons p ps ih =>
    cases p with
    | mk a b =>
      intro i
      let x := xs.take (bitsUsed a)
      let y := (xs.drop (bitsUsed a)).take (bitsUsed b)
      let v := axisRun x a i
      let w := axisRun y b v.next
      let z := Hist.patch v.value w.value w.next
      let t := xs.drop (bitsUsed a + bitsUsed b)
      exact Forward.append (axisSafe x a i) (Forward.append (axisSafe y b v.next)
        (Forward.append (Forward.gridSafe v.value w.value w.next)
          (Forward.append (ih t z.next) (Forward.unit ([] : Signals) 0))))
theorem allowed (d : Input) : Forward.legal (Forward.gates d) := by
  have h : Forward.gates d = Signal.records d.extra (cutoff d) (d.r-1) ++ Signal.rest d := rfl
  rw [h]
  exact Forward.append (Forward.sequence _ _ _) (terminalSafe _ _ _)
#print axioms productSafe
#print axioms gridSafe
#print axioms axisSafe
#print axioms terminalSafe
#print axioms allowed
end SatReview.Gen.Hist.VM.Tensor

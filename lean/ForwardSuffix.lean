import ForwardAxis
namespace SatReview.Gen.Hist.VM.Forward
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
theorem gridSafe (xs ys : Signals) : safe (pairsLog (f:=Hist.term)
    (fun x y => majLog x y root true) xs ys) := by
  unfold pairsLog
  apply Forward.seq
  · apply eachSafe
    intro _
    apply eachSafe
    exact fun _ => majSafe _ _ _ _
  exact fun _ => Forward.unit _
theorem axisSafe (xs : Signals) (b : Gen.Block) : safe (axisLog xs [b]) := by
  intro i
  have e : (axisLog xs [b] i).gates = (fixedLog (xs.take b.width) b i).gates ++ [] := rfl
  rw [e,Tile.emptyRight]
  exact fixedSafe _ _ i
theorem repeated (b : Gen.Block) (c : Nat) (xs : Signals) :
    safe (terminalsLog xs (Panels.pairs b c)) := by
  induction c generalizing xs with
  | zero => intro i y h; cases h
  | succ c ih =>
    intro i
    rw [Panels.pairs,copyPairs,Duplex.logStep]
    apply Forward.append _ (ih _ _)
    unfold Duplex.records Duplex.two Duplex.gates Tile.grid
    exact Forward.append (Forward.append (axisSafe _ _ _) (axisSafe _ _ _)) (gridSafe _ _ _)
theorem stepSafe (e j : Nat) (xs : Signals) : safe (Signal.logs e j xs) := by
  unfold Signal.logs
  apply Forward.seq
  · intro _
    apply Forward.append
    · apply singleOk
      exact True.intro
    apply singleOk
    exact True.intro
  exact fun _ => Forward.unit _
theorem sequence (e k : Nat) : safe (stepsLog (p:=Signal.step e) (x:=[]) (Signal.logs e) k) := by
  induction k with
  | zero => exact Forward.unit _
  | succ k ih =>
    rw [stepsLog]
    apply Forward.seq ih
    exact fun _ => stepSafe _ _ _
#print axioms gridSafe
#print axioms axisSafe
#print axioms repeated
#print axioms stepSafe
#print axioms sequence
end SatReview.Gen.Hist.VM.Forward

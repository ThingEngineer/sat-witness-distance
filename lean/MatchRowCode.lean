import MatchRowBegin
namespace SatReview.Gen.Hist.VM.MatchRow
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
theorem initial (n m : Nat) : Direct.word m n = bits n 0 m := by
  apply Direct.serialEq
  intro j _
  rw [Nat.zero_add]
  rfl
theorem correct {d : Nat} (xs : Signals) (n i : Nat) (g : Bits) (r : Bank)
    (a : Tile.signed xs) (b : Small xs d)
    (l : 2*(i+xs.length) ≤ d) (m : xs.length ≤ d) :
    Good d MatchRow.code (MatchRow.start g i (Direct.word xs.length n) (outputBits xs []) r)
      (finish g i (signsFor xs n) r) := by
  rw [initial]
  let f := fun v : Bool => if v then active else put 4 true
  have e : signsFor xs n = signs xs n 0 := rfl
  rw [e]
  cases xs with
  | nil =>
    exact chooseBit [g,Signal.digit i,[],[],[],[]] [] r false f
      (write d [g,Signal.digit i,[],[]] [] ([]::[]::r) true)
  | cons x xs =>
    rw [List.length_cons,bitsStep,signStep x xs n 0 (a x (.head _))]
    let y := bitAt x (digit n 0)
    let w := bits n 1 xs.length
    let t := outputBits xs []
    have h := firstOk (d:=d) g i x (digit n 0) w t r (b x (.head _))
    have k := restOk (d:=d) g i n y xs r (fun x hx => a x (.tail _ hx))
      (fun x hx => b x (.tail _ hx)) (b x (.head _))
      (Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.le_succ _)) l) (Nat.le_of_succ_le m)
    exact chooseBit [g,Signal.digit i,[],[],[],digit n 0::w] (packetWord (outKey x) t) r true f
      (h.next k)
#print axioms initial
#print axioms correct
end SatReview.Gen.Hist.VM.MatchRow

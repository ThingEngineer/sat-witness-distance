import DuplexProduct
namespace SatReview.Gen.Hist.VM.Duplex
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
theorem dropTwice (xs : Signals) (k n : Nat) : (xs.drop k).drop n = xs.drop (k+n) := by
  induction k generalizing xs with
  | zero => rw [Nat.zero_add]; rfl
  | succ k ih =>
    rw [Nat.succ_add]
    cases xs with
    | nil => cases n <;> rfl
    | cons _ xs => exact ih xs
def pairLog (b : Gen.Block) (xs : Signals) (i k : Nat) (ps : Pairs) :=
  let a := axisRun (xs.take k) [b] i
  let w := (xs.drop k).take k
  let t := axisRun w [b] a.next
  let z := patch a.value t.value t.next
  (axisLog (xs.take k) [b] i).gates ++ ((axisLog w [b] a.next).gates ++
    (Tile.grid a.value t.value t.next ++ ((terminalsLog (xs.drop (k+k)) ps z.next).gates ++ [])))
theorem logStep (b : Gen.Block) (xs : Signals) (i : Nat) (ps : Pairs) :
    (terminalsLog xs (([b],[b])::ps) i).gates =
      records b xs i ++ (terminalsLog (rest b xs) ps (product b xs i).next).gates := by
  have e : (terminalsLog xs (([b],[b])::ps) i).gates = pairLog b xs i (bitsUsed [b]) ps := rfl
  have l : bitsUsed [b] = b.width := usedCons b []
  rw [e,l]
  dsimp only [pairLog,records,two,rest]
  rw [Tile.emptyRight,dropTwice,catLaw,catLaw]
  rfl
def pairResult (b : Gen.Block) (xs : Signals) (i k : Nat) (ps : Pairs) :=
  let a := axisRun (xs.take k) [b] i
  let t := axisRun ((xs.drop k).take k) [b] a.next
  let z := patch a.value t.value t.next
  z.value ++ (terminals (xs.drop (k+k)) ps z.next).value
theorem outputStep (b : Gen.Block) (xs : Signals) (i : Nat) (ps : Pairs) :
    (terminals xs (([b],[b])::ps) i).value =
      (product b xs i).value ++ (terminals (rest b xs) ps (product b xs i).next).value := by
  have e : (terminals xs (([b],[b])::ps) i).value = pairResult b xs i (bitsUsed [b]) ps := rfl
  have l : bitsUsed [b] = b.width := usedCons b []
  rw [e,l,rest,dropTwice]
  rfl
#print axioms dropTwice
#print axioms logStep
#print axioms outputStep
end SatReview.Gen.Hist.VM.Duplex

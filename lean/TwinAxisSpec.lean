import TwinAxisFinal
namespace SatReview.Gen.Hist.VM.TwinAxis
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def axis (b : Gen.Block) (n : Nat) := repeated b (n+1)
def width (b : Gen.Block) (n : Nat) := bitsUsed (axis b n)
def axes (b : Gen.Block) (n : Nat) : Pairs := [(axis b n,axis b n)]
def left (b : Gen.Block) (xs : Signals) (i n : Nat) :=
  Cascade.value b (xs.take (TwinAxis.width b n)) i n
def right (b : Gen.Block) (xs : Signals) (i n : Nat) :=
  Cascade.value b (xs.drop (TwinAxis.width b n)) (left b xs i n).next n
def edge (b : Gen.Block) (xs : Signals) (i n : Nat) (g : Bits) :=
  Cascade.print b (xs.take (TwinAxis.width b n)) i n g
def both (b : Gen.Block) (xs : Signals) (i n : Nat) (g : Bits) :=
  Cascade.print b (xs.drop (TwinAxis.width b n)) (left b xs i n).next n (edge b xs i n g)
def done (b : Gen.Block) (xs : Signals) (i n : Nat) :=
  let y := right b xs i n
  Hist.patch (left b xs i n).value y.value y.next
def printed (b : Gen.Block) (xs : Signals) (i n : Nat) (g : Bits) :=
  let y := right b xs i n
  Tile.written (left b xs i n).value y.value y.next (both b xs i n g)
variable (b : Gen.Block) (xs : Signals) (i n : Nat) (g : Bits)
theorem size : TwinAxis.width b n = b.width*(n+1) := (repeatShape b (n+1)).right.right
theorem split {k : Nat} (l : xs.length = k+k) :
    (xs.take k).length = k ∧ (xs.drop k).length = k := by
  have h := Duplex.len xs k (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq l.symm))
  exact ⟨h.left,Nat.le_antisymm (Duplex.cancel (Nat.le_of_eq (h.right.trans l)))
    (Duplex.cancel (Nat.le_of_eq (h.right.trans l).symm))⟩
theorem full (l : xs.length = TwinAxis.width b n + TwinAxis.width b n) :
    (terminals xs (axes b n) i).value = (TwinAxis.done b xs i n).value ∧
    tape (terminalsLog xs (axes b n) i).gates g = printed b xs i n g := by
  let k := TwinAxis.width b n
  let x := left b xs i n
  let z := xs.drop k
  have a := Columns.takeAll z
  have zlen : z.length = k := (split xs l).right
  rw [zlen] at a
  have t : (terminalsLog xs (axes b n) i).gates =
      Cascade.records b (xs.take k) i n ++ (Cascade.records b (z.take k) x.next n ++
      (Tile.grid x.value (Cascade.value b (z.take k) x.next n).value
        (Cascade.value b (z.take k) x.next n).next ++ ([] ++ []))) := rfl
  have u : (terminals xs (axes b n) i).value =
      (Hist.patch x.value (Cascade.value b (z.take k) x.next n).value
        (Cascade.value b (z.take k) x.next n).next).value ++ [] := rfl
  rw [u,t,a,Tile.emptyRight,Tile.emptyRight,tapeJoin,tapeJoin]
  exact ⟨by
    have e (v : Signals) : v++[] = v := by
      induction v with
      | nil => rfl
      | cons w _ ih => exact congrArg (List.cons w) ih
    exact e _,rfl⟩
#print axioms size
#print axioms split
#print axioms full
end SatReview.Gen.Hist.VM.TwinAxis

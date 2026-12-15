import AwareAxis
namespace SatReview.Gen.Hist.VM.Aware
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
open SatReview.Gen.Hist.VM.Knowledge
variable {c i : Nat} {a : Env} {es : Knowledge.Table}
theorem both (b : Gen.Block) (h : b.rows.length = 2^b.width) (n : Nat) (xs : Signals)
    (l : xs.length = TwinAxis.width b n + TwinAxis.width b n)
    (u : knows a es xs) (z : Known a es 0) (p : c ≤ i)
    (v : correct a (terminalsLog xs (TwinAxis.axes b n) i).gates) :
    Span a c i (terminals xs (TwinAxis.axes b n) i).next es
      (Knowledge.run (terminalsLog xs (TwinAxis.axes b n) i).gates es) := by
  let k := TwinAxis.width b n
  let x := TwinAxis.left b xs i n
  let ys := (xs.drop k).take k
  let y := Cascade.value b ys x.next n
  have t : (terminalsLog xs (TwinAxis.axes b n) i).gates =
      Cascade.records b (xs.take k) i n ++ (Cascade.records b ys x.next n ++
      (Tile.grid x.value y.value y.next ++ [])) := rfl
  rw [Tile.emptyRight] at t
  rw [t] at v
  have r := (Knowledge.split _ _ _).mp v
  have s := (Knowledge.split _ _ _).mp r.right
  have a := TwinAxis.split xs l
  have j : ys.length = k := (Duplex.len _ _ (Nat.le_of_eq a.right.symm)).left
  have f := Aware.axis b h n (xs.take k) (Nat.le_of_eq ((TwinAxis.size b n).symm.trans a.left.symm))
    (fromEvery (everyTake (toEvery _ xs u) _)) z p r.left
  have e := f.right.left.ext
  have g := Aware.axis b h n ys (Nat.le_of_eq ((TwinAxis.size b n).symm.trans j.symm))
    (e.all (fromEvery (everyTake (everyDrop (toEvery _ xs u) _) _))) (e.keep _ z) f.left s.left
  have w := g.right.left.ext
  have q := Knowledge.grid _ _ (w.all f.right.right) g.right.right (w.keep _ (e.keep _ z)) g.left s.right
  rw [t,Knowledge.join,Knowledge.join]
  exact f.right.left.join (g.right.left.join q.right)
#print axioms both
end SatReview.Gen.Hist.VM.Aware

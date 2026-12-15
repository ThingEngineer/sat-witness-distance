import TwinAxisStart
namespace SatReview.Gen.Hist.VM.TwinAxis
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def post := Flow.join Tile.machine (Flow.join Final Complete.assemble)
def pad (r : Bank) : Bank := []::[]::[]::[]::[]::[]::[]::r
def result (b : Gen.Block) (xs : Signals) (i n : Nat) (g : Bits) (r : Bank) :=
  Emit.start (outputBits (TwinAxis.done b xs i n).value (printed b xs i n g)) (pad r)
variable (b : Gen.Block) (xs : Signals) (i n : Nat) (g : Bits) (r : Bank)
theorem postOk (p : i ≤ g.length) (l : xs.length = TwinAxis.width b n + TwinAxis.width b n) :
    let y := right b xs i n
    Executes post (Tile.entry (left b xs i n).value y.value y.next (both b xs i n g) [false] (spare r))
      (result b xs i n g r) := by
  let k := TwinAxis.width b n
  let x := left b xs i n
  let y := right b xs i n
  let z := TwinAxis.done b xs i n
  let v := printed b xs i n g
  have a := split xs l
  have j : b.width*(n+1) ≤ (xs.take k).length :=
    Nat.le_of_eq ((size b n).symm.trans a.left.symm)
  have h : b.width*(n+1) ≤ (xs.drop k).length :=
    Nat.le_of_eq ((size b n).symm.trans a.right.symm)
  have u := Cascade.fresh b (xs.take k) i n g p
  have w := Cascade.fresh b (xs.drop k) x.next n (edge b xs i n g) u
  have e := (Cascade.done b (xs.take k) i n _ g p j (Nat.le_refl _)).right
  have f := (Cascade.done b (xs.drop k) x.next n _ (edge b xs i n g) u h (Nat.le_refl _)).right
  have t := Tile.generated x.value y.value (both b xs i n g) [false] (spare r) e f w
  have m := FinalOk v (Signal.digit z.next) (pending z.value [false]) ([]::pad r)
  exact Flow.link t (Flow.link m (Complete.assembleOk z.value v (Signal.digit z.next) [] [] [] [] [] (pad r)))
#print axioms postOk
end SatReview.Gen.Hist.VM.TwinAxis

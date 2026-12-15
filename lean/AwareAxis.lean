import AwareDecompose
namespace SatReview.Gen.Hist.VM.Aware
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
open SatReview.Gen.Hist.VM.Knowledge
variable {c i : Nat} {a : Env} {es : Knowledge.Table}
theorem axis (b : Gen.Block) (h : b.rows.length = 2^b.width) (n : Nat) (xs : Signals)
    (l : b.width*(n+1) ≤ xs.length) (u : knows a es xs) (z : Known a es 0) (p : c ≤ i)
    (v : correct a (Cascade.records b xs i n)) :
    let w := Cascade.value b xs i n
    let fs := Knowledge.run (Cascade.records b xs i n) es
    c ≤ w.next ∧ Span a c i w.next es fs ∧ knows a fs w.value := by
  induction n generalizing i es xs with
  | zero =>
    have j := Cascade.enough l
    have e := Cascade.first b xs i [] j
    dsimp only
    rw [first b xs i j] at v
    rw [e.left,e.right.left,first b xs i j]
    exact Knowledge.side b xs h j u z p v
  | succ n ih =>
    have j := Cascade.enough l
    have e := Cascade.step b xs i n [] j
    have k := step b xs i n j
    dsimp only at k
    rw [k] at v
    have r := (Knowledge.split _ _ _).mp v
    have s := (Knowledge.split _ _ _).mp r.right
    have x := Knowledge.side b xs h j u z p r.left
    have f := x.right.left.ext
    have y := ih (xs.drop b.width) (Cascade.fewer l)
      (f.all (fromEvery (everyDrop (toEvery _ xs u) _))) (f.keep _ z) x.left s.left
    have t := y.right.left.ext
    have a := Aware.grid _ _ (t.all x.right.right) y.right.right (t.keep _ (f.keep _ z)) y.left s.right
    dsimp only
    rw [e.left,e.right.left,k,Knowledge.join,Knowledge.join]
    exact ⟨a.left,x.right.left.join (y.right.left.join a.right.left),a.right.right⟩
#print axioms axis
end SatReview.Gen.Hist.VM.Aware

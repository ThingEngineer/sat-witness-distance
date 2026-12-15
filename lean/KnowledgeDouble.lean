import KnowledgeGrid
namespace SatReview.Gen.Hist.VM.Knowledge
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
variable {c i j k : Nat} {a : Env} {es fs gs : Table}
theorem side (b : Gen.Block) (xs : Signals) (h : b.rows.length = 2^b.width)
    (l : b.width ≤ xs.length) (u : knows a es xs) (z : Known a es 0) (p : c ≤ i)
    (v : correct a (Duplex.gates b xs i)) :
    let fs := Knowledge.run (Duplex.gates b xs i) es
    let t := Duplex.side b xs i
    c ≤ t.next ∧ Span a c i t.next es fs ∧ knows a fs t.value := by
  let ys := xs.take b.width
  have q : rowOK b (ys.take b.width) := by
    have m : ys.length = b.width := (Duplex.len _ _ l).left
    rw [rowOK,(Duplex.len ys b.width (Nat.le_of_eq m.symm)).left]
    exact h
  exact axis ys b (fromEvery (everyTake (toEvery _ xs u) _)) z p q v
theorem double (b : Gen.Block) (xs : Signals) (h : b.rows.length = 2^b.width)
    (l : b.width+b.width ≤ xs.length) (u : knows a es xs) (z : Known a es 0) (p : c ≤ i)
    (v : correct a (Duplex.records b xs i)) :
    let fs := Knowledge.run (Duplex.records b xs i) es
    let t := Duplex.product b xs i
    c ≤ t.next ∧ Span a c i t.next es fs := by
  rw [Duplex.records,Duplex.two] at v
  have w := (Knowledge.split _ _ _).mp v
  have q := (Knowledge.split _ _ _).mp w.left
  have r := side b xs h (Nat.le_trans (Nat.le_add_right _ _) l) u z p q.left
  have e := r.right.left.ext
  have y := side b (xs.drop b.width) h (Duplex.cancel (Nat.le_trans l
    (Nat.le_of_eq (Duplex.len xs b.width (Nat.le_trans (Nat.le_add_right _ _) l)).right.symm)))
    (e.all (fromEvery (everyDrop (toEvery _ xs u) _))) (e.keep _ z) r.left q.right
  have f := y.right.left.ext
  have t := grid _ _ (f.all r.right.right) y.right.right (f.keep _ (e.keep _ z)) y.left w.right
  dsimp only
  rw [Duplex.records,Duplex.two,Knowledge.join,Knowledge.join]
  exact ⟨t.left,(r.right.left.join y.right.left).join t.right⟩
#print axioms side
#print axioms double
end SatReview.Gen.Hist.VM.Knowledge

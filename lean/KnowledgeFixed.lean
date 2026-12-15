import KnowledgeReserve
namespace SatReview.Gen.Hist.VM.Knowledge
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
variable {c i j k : Nat} {a : Env} {es fs gs : Table}
theorem fixed (xs : Signals) (b : Gen.Block) (u : knows a es xs) (z : Known a es 0)
    (p : c ≤ i) (h : rowOK b xs) (v : correct a (fixedLog xs b i).gates) :
    let fs := Knowledge.run (fixedLog xs b i).gates es
    let t := fixedTable xs b i
    c ≤ t.next ∧ Span a c i t.next es fs ∧ knows a fs t.value := by
  let w := b.rows.getD 0 []
  let t := outBus b i
  let g := (Columns.log w i).gates
  let f := (Matrix.logs xs t.value b.rows.enum t.next).gates
  have e : (fixedLog xs b i).gates = g++f := congrArg (List.append g) (Tile.emptyRight f)
  rw [e] at v
  have r : Fresh i w.length t := freshBooleans i w
  have j : c ≤ t.next := by rw [r.next]; exact Nat.le_trans p (Nat.le_add_right _ _)
  have y := Knowledge.matrix xs t.value b u z (lower r p) j h ((Knowledge.split _ _ _).mp v).right
  dsimp only
  rw [e,Knowledge.join,show Knowledge.run g es = es from reserve w i es]
  exact ⟨y.left,fill r y.right.right y.right.left,
    fromEvery (allGet (fun x : Aux => Known a (Knowledge.run f es) x.id) Gen.root t.value y.right.right)⟩
theorem axis (xs : Signals) (b : Gen.Block) (u : knows a es xs) (z : Known a es 0)
    (p : c ≤ i) (h : rowOK b (xs.take b.width)) (v : correct a (axisLog xs [b] i).gates) :
    let fs := Knowledge.run (axisLog xs [b] i).gates es
    let t := axisRun xs [b] i
    c ≤ t.next ∧ Span a c i t.next es fs ∧ knows a fs t.value := by
  have e : (axisLog xs [b] i).gates = (fixedLog (xs.take b.width) b i).gates :=
    Tile.emptyRight _
  rw [e] at v
  dsimp only
  rw [e]
  exact Knowledge.fixed _ _ (fromEvery (everyTake (toEvery _ xs u) _)) z p h v
#print axioms fixed
#print axioms axis
end SatReview.Gen.Hist.VM.Knowledge

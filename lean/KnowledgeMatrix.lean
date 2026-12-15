import KnowledgeRow
namespace SatReview.Gen.Hist.VM.Knowledge
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
variable {c i j k : Nat} {a : Env} {es fs gs : Table}
theorem rows (xs ys : Signals) (ps : Matrix.RowsB) (u : knows a es xs) (z : Known a es 0)
    (l : Knowledge.after c ys) (b : c ≤ i) (v : correct a (Matrix.logs xs ys ps i).gates) :
    let fs := Knowledge.run (Matrix.logs xs ys ps i).gates es
    let j := (Matrix.allRows xs ys ps i).next
    c ≤ j ∧ Span a c i j es fs ∧ Every (acquired a fs xs ys) ps := by
  induction ps generalizing es i with
  | nil => exact ⟨b,Span.refl _ _ _ _,True.intro⟩
  | cons p ps ih =>
    let j := (Matrix.part xs ys p i).next
    let f := (Matrix.logB xs ys p i).gates
    let g := (Matrix.logs xs ys ps j).gates
    have eq : (Matrix.logs xs ys (p::ps) i).gates = f++g := forStep (Matrix.logB xs ys) p ps i
    rw [eq] at v
    have t := (Knowledge.split _ _ _).mp v
    have h := Knowledge.row xs ys p u z l b t.left
    have e := h.right.left.ext
    have m := ih (e.all u) (e.keep 0 z) h.left t.right
    dsimp only
    rw [eq,Knowledge.join]
    exact ⟨m.left,h.right.left.join m.right.left,⟨fun r n hn =>
      m.right.left.ext.keep _ (h.right.right r n hn),m.right.right⟩⟩
theorem matrix (xs ys : Signals) (b : Gen.Block) (u : knows a es xs) (z : Known a es 0)
    (l : Knowledge.after c ys) (p : c ≤ i) (h : rowOK b xs)
    (v : correct a (Matrix.logs xs ys b.rows.enum i).gates) :
    let fs := Knowledge.run (Matrix.logs xs ys b.rows.enum i).gates es
    let j := (Matrix.allRows xs ys b.rows.enum i).next
    c ≤ j ∧ Span a c i j es fs ∧ ∀ n, n < ys.length → Known a fs (ys.getD n Gen.root).id := by
  have t := Knowledge.rows xs ys b.rows.enum u z l p v
  have lt : Hist.address a xs < b.rows.length := by rw [h]; exact (addrBits _ _).left
  have e := (enumEvery _ b.rows 0 []).mp t.right.right (Hist.address a xs) lt
  rw [Nat.zero_add] at e
  exact ⟨t.left,t.right.left,e rfl⟩
#print axioms rows
#print axioms matrix
end SatReview.Gen.Hist.VM.Knowledge

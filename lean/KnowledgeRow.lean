import KnowledgeWritesAll
namespace SatReview.Gen.Hist.VM.Knowledge
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
variable {c i j k : Nat} {a : Env} {es fs gs : Table}
def acquired (a : Env) (es : Table) (xs ys : Signals) (p : Nat × Bits) :=
  Hist.address a xs = p.fst → ∀ j, j < ys.length → Known a es (ys.getD j Gen.root).id
def after (c : Nat) (ys : Signals) := Every (fun y : Aux => c ≤ y.id) ys
theorem row (xs ys : Signals) (p : Nat × Bits) (u : knows a es xs) (z : Known a es 0)
    (l : Knowledge.after c ys) (b : c ≤ i) (v : correct a (Matrix.logB xs ys p i).gates) :
    let fs := Knowledge.run (Matrix.logB xs ys p i).gates es
    let j := (Matrix.part xs ys p i).next
    c ≤ j ∧ Span a c i j es fs ∧ acquired a fs xs ys p := by
  let w := signsFor xs p.fst
  let h := Gen.indicator w i
  let f := (indicatorLog w i).gates
  let g := (Emit.writeLog ys h.value p.snd h.next).gates
  have t := (Knowledge.split a f g).mp v
  have r := Knowledge.indicator w (Knowledge.signs xs u p.fst) z b t.left
  have e := rowWrite ys h.value p.snd h.next r.right.right (r.right.left.ext.keep 0 z) l t.right
  have j : (Matrix.part xs ys p i).next = h.next := Stamp.sameNext _ _ _ _
  show c ≤ (Matrix.part xs ys p i).next ∧
    Span a c i (Matrix.part xs ys p i).next es (Knowledge.run (f++g) es) ∧
    acquired a (Knowledge.run (f++g) es) xs ys p
  rw [j,Knowledge.join]
  refine ⟨r.left,⟨r.right.left.ext.join e.left,fun n m t => e.left.keep _ (r.right.left.covers n m t)⟩,?_⟩
  intro hx
  have lt := (addrBits a xs).left
  rw [hx] at lt
  have ok : valid a h.rows := by
    rw [← (indicatorLog w i).agrees]
    exact t.left
  exact e.right ((indicatorExact a xs i p.fst lt ok).mpr hx)
#print axioms row
end SatReview.Gen.Hist.VM.Knowledge

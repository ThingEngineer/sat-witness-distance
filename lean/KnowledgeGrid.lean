import KnowledgeFixed
namespace SatReview.Gen.Hist.VM.Knowledge
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
variable {c i j k : Nat} {a : Env} {es fs gs : Table}
theorem line (x : Aux) (ys : Signals) (hx : Known a es x.id) (hy : knows a es ys)
    (z : Known a es 0) (p : c ≤ i) (h : correct a (Tile.line x ys i)) :
    let j := (arm x ys i).next
    c ≤ j ∧ Span a c i j es (Knowledge.run (Tile.line x ys i) es) := by
  induction ys generalizing i es with
  | nil => exact ⟨p,Span.refl _ _ _ _⟩
  | cons y ys ih =>
    let f : Gates := [.maj x y Gen.root i true]
    let g := Tile.line x ys (i+1)
    have e : Tile.line x (y::ys) i = f++g := Tile.lineStep _ _ _ _
    rw [e] at h
    have t := (Knowledge.split _ _ _).mp h
    have u := Knowledge.majority x y Gen.root true p hx (hy _ (.head _)) z t.left
    have v := ih (u.ext.keep _ hx) (fun b hb => u.ext.keep _ (hy b (.tail y hb)))
      (u.ext.keep _ z) (Nat.le_succ_of_le p) t.right
    rw [e,Knowledge.join]
    exact ⟨v.left,u.join v.right⟩
theorem grid (xs ys : Signals) (hx : knows a es xs) (hy : knows a es ys)
    (z : Known a es 0) (p : c ≤ i) (h : correct a (Tile.grid xs ys i)) :
    let j := (patch xs ys i).next
    c ≤ j ∧ Span a c i j es (Knowledge.run (Tile.grid xs ys i) es) := by
  induction xs generalizing i es with
  | nil => exact ⟨p,Span.refl _ _ _ _⟩
  | cons x xs ih =>
    rw [Tile.gridStep] at h
    have t := (Knowledge.split _ _ _).mp h
    have u := Knowledge.line x ys (hx _ (.head _)) hy z p t.left
    have e := u.right.ext
    have v := ih (fun b hb => e.keep _ (hx b (.tail x hb))) (e.all hy)
      (e.keep _ z) u.left t.right
    rw [Tile.gridStep,Knowledge.join]
    exact ⟨v.left,u.right.join v.right⟩
#print axioms line
#print axioms grid
end SatReview.Gen.Hist.VM.Knowledge

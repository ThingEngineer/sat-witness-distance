import AwareProduct
namespace SatReview.Gen.Hist.VM.Aware
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
open SatReview.Gen.Hist.VM.Knowledge
variable {c i : Nat} {a : Env} {es : Knowledge.Table}
theorem combine {xs ys : Signals} (h : knows a es xs) (k : knows a es ys) :
    knows a es (xs++ys) := by
  induction xs with
  | nil => exact k
  | cons x xs ih =>
    intro z m
    cases m with
    | head => exact h _ (.head _)
    | tail _ l => exact ih (fun y hy => h y (.tail x hy)) z l
theorem line (x : Aux) (ys : Signals) (hx : Known a es x.id) (hy : knows a es ys)
    (z : Known a es 0) (p : c ≤ i) (h : correct a (Tensor.line x ys i)) :
    let w := (Tensor.arm x ys i)
    let fs := (Knowledge.run (Tensor.line x ys i) es)
    c ≤ w.next ∧ Span a c i w.next es fs ∧ knows a fs w.value := by
  induction ys generalizing i es with
  | nil => exact ⟨p,Span.refl _ _ _ _,by intro x h; cases h⟩
  | cons y ys ih =>
    let f := (timesLog x y i).gates
    let g := Tensor.line x ys (i+4)
    have e : Tensor.line x (y::ys) i = f++g := Tensor.lineStep _ _ _ _
    rw [e] at h
    have t := (Knowledge.split _ _ _).mp h
    have u := Aware.product x y p hx (hy _ (.head _)) z t.left
    have v := ih (u.ext.keep _ hx) (fun b hb => u.ext.keep _ (hy b (.tail y hb)))
      (u.ext.keep _ z) (Nat.le_trans p (Nat.le_add_right i 4)) t.right
    rw [e,Knowledge.join]
    refine ⟨v.left,u.join v.right.left,?_⟩
    intro t ht
    cases ht with
    | head => exact v.right.left.ext.keep _ (u.covers (i+3) (Nat.le_add_right _ _) (Nat.le_refl _))
    | tail _ l => exact v.right.right _ l
theorem grid (xs ys : Signals) (hx : knows a es xs) (hy : knows a es ys)
    (z : Known a es 0) (p : c ≤ i) (h : correct a (Tensor.grid xs ys i)) :
    let w := (Tensor.patch xs ys i)
    let fs := (Knowledge.run (Tensor.grid xs ys i) es)
    c ≤ w.next ∧ Span a c i w.next es fs ∧ knows a fs w.value := by
  induction xs generalizing i es with
  | nil => exact ⟨p,Span.refl _ _ _ _,by intro x h; cases h⟩
  | cons x xs ih =>
    rw [Tensor.gridStep] at h
    have t := (Knowledge.split _ _ _).mp h
    have u := Aware.line x ys (hx _ (.head _)) hy z p t.left
    have e := u.right.left.ext
    have v := ih (fun b hb => e.keep _ (hx b (.tail x hb))) (e.all hy)
      (e.keep _ z) u.left t.right
    rw [Tensor.gridStep,Knowledge.join]
    exact ⟨v.left,u.right.left.join v.right.left,
      combine (v.right.left.ext.all u.right.right) v.right.right⟩

#print axioms combine
#print axioms line
#print axioms grid
end SatReview.Gen.Hist.VM.Aware

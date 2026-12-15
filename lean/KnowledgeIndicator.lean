import KnowledgeEval
namespace SatReview.Gen.Hist.VM.Knowledge
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
variable {c i j k : Nat} {a : Env} {es fs gs : Table}
def Reliable (a : Env) (c i : Nat) (es : Table) (p : Build Aux 0) (u : Logged p) :=
  correct a (u i).gates →
    let fs := Knowledge.run (u i).gates es
    c ≤ (p i).next ∧ Span a c i (p i).next es fs ∧ Known a fs (p i).value.id
theorem extend (x : Aux) (hx : Known a es x.id) (z : Known a es 0)
    (p : Build Aux 0) (u : Logged p) (h : Reliable a c i es p u) :
    Reliable a c i es (seqB p fun y => Gen.majority y x (inv Gen.root))
      (seqLog u (fun y => majLog y x (inv Gen.root) false)) := by
  intro ok
  let j := (p i).next
  let y := (p i).value
  let gs := (u i).gates
  let t : Gates := [.maj y x (inv Gen.root) j false]
  have v := (Knowledge.split a gs t).mp ok
  have s := h v.left
  have b := Knowledge.majority y x (inv Gen.root) false s.left s.right.right
    (s.right.left.ext.keep _ hx) (s.right.left.ext.keep _ z) v.right
  show c ≤ j+1 ∧ Span a c i (j+1) es (Knowledge.run (gs++t) es) ∧ Known a (Knowledge.run (gs++t) es) j
  rw [Knowledge.join]
  exact ⟨Nat.le_succ_of_le s.left,s.right.left.join b,b.covers j (Nat.le_refl _) (Nat.lt_succ_self _)⟩
theorem fold (xs : Signals) (hx : knows a es xs) (z : Known a es 0)
    (p : Build Aux 0) (u : Logged p) (h : Reliable a c i es p u) :
    Reliable a c i es (foldAnd p xs) (andLog p u xs) := by
  induction xs generalizing p with
  | nil => exact h
  | cons x xs ih =>
    exact ih (fun y hy => hx _ (.tail x hy)) _ _ (Knowledge.extend x (hx _ (.head _)) z p u h)
theorem indicator (xs : Signals) (hx : knows a es xs) (z : Known a es 0) (h : c ≤ i) :
    Reliable a c i es (Gen.indicator xs) (indicatorLog xs) := by
  cases xs with
  | nil => exact fun _ => ⟨h,Span.refl _ _ _ _,z⟩
  | cons x xs =>
    exact Knowledge.fold xs (fun y hy => hx _ (.tail x hy)) z (Gen.done x) (unitLog x)
      (fun _ => ⟨h,Span.refl _ _ _ _,hx _ (.head _)⟩)
#print axioms extend
#print axioms fold
#print axioms indicator
end SatReview.Gen.Hist.VM.Knowledge

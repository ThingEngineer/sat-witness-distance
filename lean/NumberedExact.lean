import NumberedFormula
namespace SatReview.Gen.Hist.VM.Numbered
open Names Iso SatReview.Gen.Hist.VM.Tableau SatReview.Gen.Hist.VM.Clauses
def transform (p : Spec) (x : Bits) := encode (Clauses.rows p x)

theorem languageAt {n : Nat} (g : CNF n) (w : Width g) :
    satLanguage (putCNF g []) ↔ Has g := by
  constructor
  · intro h
    cases h with
    | intro k l =>
      cases l with
      | intro f e =>
        cases headerUnique g f [] [] e.left
        rw [(formulaDelimited g f _ _ e.left).left]
        exact e.right.right
  exact fun h => ⟨_,g,rfl,w,h⟩

theorem acceptsRows (p : Spec) (x w : Bits) (l : w.length ≤ p.limit.bound x.length)
    (h : acceptsAt p x w) : allRows (honest p.code (trace p x w)) (Clauses.rows p x) := by
  apply (exactRows _ _ _).mpr
  refine ⟨initialOk p x w l,?_,?_⟩
  · intro t u
    exact Tableau.writes (s:=trace p x w) rfl (sentinel p x w l _ u)
  intro i _ u
  have e : i = pc p.code (trace p x w (p.time.bound x.length)).pc := u
  rw [e,observed]
  exact h

theorem exactSAT (p : Spec) (x : Bits) :
    language p x ↔ satLanguage (transform p x) := by
  rw [transform,coded]
  apply Iff.trans _ (languageAt _ (width _ _)).symm
  let rs := Clauses.rows p x
  let n := (body rs).length
  constructor
  · intro h
    cases h with
    | intro w e =>
      let s := trace p x w
      let a := assign p.code s
      exact ⟨restrict (n+1) a,(finiteSat _ a).mpr
        ((check _ _ (recorded p.code s) rs (Nat.le_refl n)).mpr (acceptsRows p x w e.left e.right))⟩
  intro h
  cases h with
  | intro z l =>
    let a := SatReview.extend (n+1) z
    exact (Clauses.equivalent p x).mpr ⟨marks a,
      (check _ _ (value a) rs (Nat.le_refl n)).mp l⟩

theorem completenessOfEmitter
    (u : ∀ p : Spec, ∃ P k d, Converts P k d (transform p)) : Complete satLanguage := by
  intro L h
  cases normal h with
  | intro p e =>
    cases u p with
    | intro P a =>
      cases a with
      | intro k b =>
        cases b with
        | intro d z => exact ⟨P,k,d,transform p,z,fun x => Iff.trans (e x) (exactSAT p x)⟩
#print axioms languageAt
#print axioms acceptsRows
#print axioms exactSAT
#print axioms completenessOfEmitter
end SatReview.Gen.Hist.VM.Numbered

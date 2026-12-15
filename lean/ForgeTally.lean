import ForgeMeasure
namespace SatReview.Gen.Hist.VM.Forge
open Names Iso Aff Selector Schedule Query
def countCode := put 5 false ;; each 11 measureOne ;; put 11 false ;; each 5 returnKey
theorem countOk {n d : Nat} (es : List (Entry n)) (h : keysFit es d) (l : es.length ≤ d)
    (a s : Bits) (r : Bank) :
    Good d countCode (measuring a [] [] (keyData es) s r)
      (measuring a [] (tally es.length) (keyData es) (markers (2*es.length) s) r) := by
  let E := keyData es
  let M := tally es.length
  let S := markers (2*es.length) s
  let U := keyTemp es [false]
  let w := [[],[],[],[],a,U,[],[],[],[],M]
  have f := write d [[],[],[],[],a] [] ([]::[]::[]::[]::[]::E::[]::s::r) false
  have b := countKeys es h a [false] [] s r
  have appNil (w : Bits) : w ++ [] = w := by
    induction w with
    | nil => rfl
    | cons x _ ih => exact congrArg (List.cons x) ih
  rw [appNil] at b
  have u := Walk.exit w [] ([]::S::r) b l
  have v := write d w [] ([]::S::r) false
  have k := Walk.exit [[],[],[],[],a] [] ([]::[]::[]::[]::M::E::[]::S::r)
    (returnAll es h a [false] [] M [] (S::r)) l
  exact f.next (u.next (v.next k))
#print axioms countOk
end SatReview.Gen.Hist.VM.Forge

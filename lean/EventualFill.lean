import CutsManuscript
namespace SatReview.Gen.Hist.VM.Eventual
open Names Iso Aff
open Patch
theorem fill (q : Chance) (m : Program) (L : Nat) {n : Nat} (g : CNF n) (w : Width g) (a : Has g)
    (u : L ≤ n → AtLeast q.num q.den (fuel m (putCNF g []))
      (fun b => Close Half g (output m (putCNF g []) b n))) :
    AtLeast q.num q.den (fuel m (putCNF g []))
      (fun b => Close Half g (SelfReduce.word n (Patch.answer m L (putCNF g []) b))) := by
  cases e : Selector.choose L (putCNF g []) with
  | true =>
    unfold Patch.answer Direct.report
    rw [if_pos e]
    exact u (cutoff g e)
  | false =>
    cases solved g w a L e with
    | intro y p =>
      refine ⟨tapes _,allGood _ ?_ _,Nat.mul_le_mul_right _ (Nat.le_of_lt q.belowOne)⟩
      intro b
      unfold Patch.answer
      rw [p.left]
      exact SelfReduce.near g y p.right
theorem passRate (q : Chance) {n : Nat} (g : CNF n) {c d : Clock} {P : Listing} {k : Nat}
    {f : OutputLaw.Response} (a : OutputLaw.Client c d P k (putCNF g []) f)
    (h : AtLeast q.num q.den (c.bound (putCNF g []).length)
      (fun b => Close Half g (SelfReduce.word n (f b)))) :
    AtLeast q.num q.den (fuel (OutputLaw.driver c d P k) (putCNF g []))
      (fun b => Close Half g (output (OutputLaw.driver c d P k) (putCNF g []) b n)) :=
  transport a (fun y => Close Half g (SelfReduce.word n y)) (fun y => halfCases g (SelfReduce.word n y)) h


#print axioms fill
#print axioms passRate
end SatReview.Gen.Hist.VM.Eventual

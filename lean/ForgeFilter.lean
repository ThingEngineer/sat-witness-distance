import ForgeInsert
namespace SatReview.Gen.Hist.VM.Forge
open Names Iso Aff Selector Schedule Query
variable {n d : Nat}
theorem filterWalk (l : n ≤ d) (g : CNF n) (h : trueTriples g) (k : g.length ≤ d)
    (s : Bits) (r : Bank) :
    Walk d 9 insertNew g.length (desk [false] (back g s) r) (desk (front (keepLast g)) s r) := by
  induction g generalizing s with
  | nil => exact Walk.nil _ _ _ _
  | cons w g ih =>
    have u := restTriples h
    have v := Nat.le_trans (Nat.le_succ _) k
    cases shape h with
    | intro x p => cases p with
      | intro y p => cases p with
        | intro z p =>
          cases p
          exact (ih u v (true::encClause [x,y,z] s)).append (newRow l x y z g u v s r)

def filterCode := put 7 false ;; each 9 insertNew

theorem filterOk (l : n ≤ d) (g : CNF n) (h : trueTriples g) (k : g.length ≤ d) (r : Bank) :
    Good d filterCode (desk [] (back g [false]) r) (desk (front (keepLast g)) [] r) := by
  have z := filterWalk l g h k [false] r
  exact (write d [[],[],[],[],[],[],[]] [] ([]::back g [false]::r) false).next
    (Walk.exit [[],[],[],[],[],[],[],front (keepLast g),[]] [] r z k)
#print axioms filterWalk
#print axioms filterOk
end SatReview.Gen.Hist.VM.Forge

import ForgeScan
namespace SatReview.Gen.Hist.VM.Forge
open Names Iso Aff Selector Schedule Query
variable {n d : Nat}
theorem restoreAll (l : n ≤ d) (g : CNF n) (h : trueTriples g)
    (f a b c t : Bits) (r : Bank) :
    Walk d 8 rewind g.length (seat f a b c [false] (back g t) r)
      (seat f a b c (front g) t r) := by
  induction g generalizing t with
  | nil => exact Walk.nil _ _ _ _
  | cons w g ih =>
    have u := restTriples h
    cases shape h with
    | intro x p => cases p with
      | intro y p => cases p with
        | intro z p =>
          cases p
          exact (ih u (true::encClause [x,y,z] t)).append
            (restoreOne l x y z f a b c (front g) t r)

def detect := put 0 false ;; put 8 false ;; each 7 visit ;; put 7 false ;; each 8 rewind

theorem detectOk (l : n ≤ d) (a b c : Lit n) (g : CNF n) (h : trueTriples g)
    (k : g.length ≤ d) (r : Bank) :
    Good d detect (seat [] (signed a) (signed b) (signed c) (front g) [] r)
      (seat [duplicateOf [a,b,c] g] (signed a) (signed b) (signed c) (front g) [] r) := by
  let A := signed a
  let B := signed b
  let C := signed c
  let u := [duplicateOf [a,b,c] g]
  let t := back g [false]
  have v := scanAll l a b c g h false [false] r
  have w := restoreAll l g h u A B C [false] r
  exact (write d [] [] (A::B::C::[]::[]::[]::front g::[]::r) false).next
    ((write d [[false],A,B,C,[],[],[],front g] [] r false).next
    ((Walk.exit [u,A,B,C,[],[],[]] [] (t::r) v k).next
    ((write d [u,A,B,C,[],[],[]] [] (t::r) false).next
    (Walk.exit [u,A,B,C,[],[],[],front g] [] r w k))))
#print axioms restoreAll
#print axioms detectOk
end SatReview.Gen.Hist.VM.Forge

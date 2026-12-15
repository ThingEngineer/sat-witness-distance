import ForgeField
namespace SatReview.Gen.Hist.VM.Forge
open Names Iso Aff Selector Schedule Query
def render := see ;; printField 4 ;; printField 5 ;; printField 6 ;; put 2 false
def buffer (a : Bits) (k : Nat) (s : Bits) (r : Bank) :=
  seat a [] (tally k) [] s [] ([]::r)

variable {n d : Nat}
theorem renderOne (l : n ≤ d) (x y z : Lit n) (a : Bits) (k : Nat) (s : Bits) (r : Bank) :
    Walk d 7 render 1 (buffer a k (true::encClause [x,y,z] s) r)
      (buffer (compactClause [x,y,z] a) (k+1) s r) := by
  let b := compactField x.idx.val x.sign a
  let c := compactField y.idx.val y.sign b
  let e := compactField z.idx.val z.sign c
  let t := s::[]::[]::r
  have v := seeOk (t:=s) l x y z a [] (tally k) [] ([]::[]::r)
  have u := printOk l x a [[],tally k,[]] (signed y::signed z::t)
  have j := printOk l y b [[],tally k,[],[]] (signed z::t)
  have m := printOk l z c [[],tally k,[],[],[]] t
  have w := write d [e,[]] (tally k) ([]::[]::[]::[]::t) false
  exact once [a,[],tally k,[],[],[],[]] (encClause [x,y,z] s) ([]::[]::r)
    (v.next (u.next (j.next (m.next w))))

theorem renderAll (l : n ≤ d) (g : CNF n) (h : trueTriples g) (a : Bits) (k : Nat) (r : Bank) :
    Walk d 7 render g.length (buffer a k (front g) r)
      (buffer (compactList g a) (g.length+k) [false] r) := by
  induction g generalizing a k with
  | nil => rw [List.length_nil,Nat.zero_add]; exact Walk.nil _ _ _ _
  | cons w g ih =>
    have u := restTriples h
    cases shape h with
    | intro x p => cases p with
      | intro y p => cases p with
        | intro z p =>
          cases p
          have e := (renderOne l x y z a k (front g) r).append (ih u (compactClause [x,y,z] a) (k+1))
          rw [List.length_cons,Nat.succ_add,← Nat.add_succ]
          rw [Nat.succ_add,Nat.zero_add] at e
          exact e
#print axioms renderOne
#print axioms renderAll
end SatReview.Gen.Hist.VM.Forge

import ForgeVisit
namespace SatReview.Gen.Hist.VM.Forge
open Names Iso Aff Selector Schedule Query
variable {n d : Nat}
theorem scanAll (l : n ≤ d) (a b c : Lit n) (g : CNF n) (h : trueTriples g)
    (f : Bool) (t : Bits) (r : Bank) :
    Walk d 7 visit g.length (seat [f] (signed a) (signed b) (signed c) (front g) t r)
      (seat [f || duplicateOf [a,b,c] g] (signed a) (signed b) (signed c)
        [false] (back g t) r) := by
  induction g generalizing f t with
  | nil => cases f <;> exact Walk.nil _ _ _ _
  | cons w g ih =>
    have u := restTriples h
    cases shape h with
    | intro x p => cases p with
      | intro y p => cases p with
        | intro z p =>
          cases p
          have o (i j k : Bool) : (i || (j || k)) = ((i || j) || k) := by cases i <;> rfl
          have q : (f || duplicateOf [a,b,c] ([x,y,z]::g)) =
              ((f || sameTest [a,b,c] [x,y,z]) || duplicateOf [a,b,c] g) := o _ _ _
          rw [q,List.length_cons,show g.length.succ = 1+g.length from Nat.add_comm g.length 1]
          exact (visitOne l a b c x y z f (front g) t r).append (ih u (f || sameTest [a,b,c] [x,y,z]) (true::encClause [x,y,z] t))

def rewind := recover ;; replaceRow ;; free
theorem restoreOne (l : n ≤ d) (x y z : Lit n) (f a b c s t : Bits) (r : Bank) :
    Walk d 8 rewind 1 (seat f a b c s (true::encClause [x,y,z] t) r)
      (seat f a b c (true::encClause [x,y,z] s) t r) := by
  have u := recoverOk (t:=t) l x y z f a b c s r
  have w := replaceRowOk l x y z f a b c s (t::r)
  have k := freeOk l x y z f a b c ((true::encClause [x,y,z] s)::t::r)
  exact once [f,a,b,c,[],[],[],s] (encClause [x,y,z] t) r (u.next (w.next k))
#print axioms scanAll
#print axioms restoreOne
end SatReview.Gen.Hist.VM.Forge

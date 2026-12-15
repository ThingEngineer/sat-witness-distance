import ForgeReset
namespace SatReview.Gen.Hist.VM.Forge
open Names Iso Aff Selector Schedule Query
def visit := see ;; matchBoth ;; gate or ;; stash ;; free
def seat (u a b c y z : Bits) (r : Bank) := u::a::b::c::[]::[]::[]::y::z::r

variable {d n : Nat}
theorem visitOne (l : n ≤ d) (a b c x y z : Lit n) (f : Bool) (s t : Bits) (r : Bank) :
    Walk d 7 visit 1
      (seat [f] (signed a) (signed b) (signed c) (true::encClause [x,y,z] s) t r)
      (seat [f || sameTest [a,b,c] [x,y,z]] (signed a) (signed b) (signed c)
        s (true::encClause [x,y,z] t) r) := by
  let A := signed a
  let B := signed b
  let C := signed c
  let u := sameTest [a,b,c] [x,y,z]
  have p := seeOk (t:=s) l x y z [f] A B C (t::r)
  have q := sameRun l a b c x y z (s::t::r) [f]
  have e := gateRun or d f u [] (A::B::C::signed x::signed y::signed z::s::t::r)
  have j := stashOk l x y z [f || u] A B C s t r
  have k := freeOk l x y z [f || u] A B C (s::(true::encClause [x,y,z] t)::r)
  exact once [[f],A,B,C,[],[],[]] (encClause [x,y,z] s) (t::r)
    (p.next (q.next (e.next (j.next k))))
#print axioms visitOne
end SatReview.Gen.Hist.VM.Forge

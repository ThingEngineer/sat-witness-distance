import ForgeRows
namespace SatReview.Gen.Hist.VM.Forge
open Names Iso Aff Selector Schedule Query
def point {n : Nat} (x : Fin n) := binary x.val
theorem pointLen {n d : Nat} (l : n ≤ d) (x : Fin n) : (point x).length ≤ d :=
  Nat.le_trans (binSize _) (Nat.le_trans (Nat.le_of_lt x.isLt) l)

def arc (v : Bool) := literalCode 1 false ;; literalCode 2 true ;; literalCode 3 v ;; put 9 true
def both := arc true ;; arc false
def edge {n : Nat} (x y z : Fin n) (v : Bool) : Clause n := [⟨x,false⟩,⟨y,true⟩,⟨z,v⟩]
def traceEdge {n : Nat} (x y z : Fin n) (t : Bits) :=
  true::encClause (edge x y z false) (true::encClause (edge x y z true) t)
def window (s x y z a b t : Bits) (r : Bank) :=
  s::x::y::z::a::b::[]::[]::[]::t::r

variable {n d : Nat}
theorem arcOk (l : n ≤ d) (x y z : Fin n) (v : Bool) (s a b t : Bits) (r : Bank) :
    Good d (arc v) (window s (point x) (point y) (point z) a b t r)
      (window s (point x) (point y) (point z) a b (true::encClause (edge x y z v) t) r) := by
  let X : Lit n := ⟨x,false⟩
  let Y : Lit n := ⟨y,true⟩
  let Z : Lit n := ⟨z,v⟩
  let u := packetWord (signed X) t
  let w := packetWord (signed Y) u
  have p := emitAt l X [s] [point y,point z,a,b,[],[],[]] t r rfl
  have q := emitAt l Y [s,point x] [point z,a,b,[],[],[]] u r rfl
  have j := emitAt l Z [s,point x,point y] [a,b,[],[],[]] w r rfl
  exact p.next (q.next (j.next (write d [s,point x,point y,point z,a,b,[],[],[]]
    (packetWord (signed Z) w) r true)))

theorem bothOk (l : n ≤ d) (x y z : Fin n) (s a b t : Bits) (r : Bank) :
    Good d both (window s (point x) (point y) (point z) a b t r)
      (window s (point x) (point y) (point z) a b (traceEdge x y z t) r) :=
  (arcOk l x y z true s a b t r).next (arcOk l x y z false s a b _ r)
#print axioms pointLen
#print axioms arcOk
#print axioms bothOk
end SatReview.Gen.Hist.VM.Forge

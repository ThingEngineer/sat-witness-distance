import ForgeRestore
namespace SatReview.Gen.Hist.VM.Forge
open Names Iso Aff Selector Schedule Query
variable {n d : Nat}
def desk (a b : Bits) (r : Bank) := seat [] [] [] [] a [] (b::r)
def retain (u : Bool) := if u then pass else keep
def insertNew := pick ;; detect ;; fork 0 retain ;; forget

theorem decideRow (l : n ≤ d) (x y z : Lit n) (b : Bool) (s : Bits) (r : Bank) :
    Good d (fork 0 retain) (seat [b] (signed x) (signed y) (signed z) s [] r)
      (seat [] (signed x) (signed y) (signed z)
        (if b then s else true::encClause [x,y,z] s) [] r) := by
  apply chooseBit [] [] (signed x::signed y::signed z::[]::[]::[]::s::[]::r) b retain
  cases b with
  | true => exact idle _ _
  | false => exact keepOk l x y z [] [] [] [] s ([]::r)

theorem newRow (l : n ≤ d) (x y z : Lit n) (g : CNF n) (h : trueTriples g)
    (k : g.length ≤ d) (s : Bits) (r : Bank) :
    Walk d 9 insertNew 1 (desk (front (keepLast g)) (true::encClause [x,y,z] s) r)
      (desk (front (keepLast ([x,y,z]::g))) s r) := by
  let w := front (keepLast g)
  let f := duplicateOf [x,y,z] (keepLast g)
  have p := pickOk (t:=s) l x y z [] [] [] [] w [] r
  have q := detectOk l x y z (keepLast g) (fun c e => h c (lastSubset g c e))
    (Nat.le_trans (subsetLen g) k) (s::r)
  have u := decideRow l x y z f w (s::r)
  have e : front (keepLast ([x,y,z]::g)) = (if duplicateOf [x,y,z] (keepLast g) then w else true::encClause [x,y,z] w) := by
    rw [keepLast]
    dsimp only
    cases duplicateOf [x,y,z] (keepLast g) <;> rfl
  rw [e]
  have a := forgetOk l x y z [] ([]::[]::[]::(if f then w else true::encClause [x,y,z] w)::[]::s::r)
  exact once [[],[],[],[],[],[],[],w,[]] (encClause [x,y,z] s) r (p.next (q.next (u.next a)))
#print axioms decideRow
#print axioms newRow
end SatReview.Gen.Hist.VM.Forge

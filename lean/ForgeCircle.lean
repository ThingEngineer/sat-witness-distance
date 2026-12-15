import ForgeSlide
namespace SatReview.Gen.Hist.VM.Forge
open Names Iso Aff Selector Schedule Query
variable {n d : Nat}
def points : Group n → Bits
  | [] => [false]
  | x::xs => true::packetWord (point x) (points xs)
def more := fetch 0 3 ;; walkEdge

theorem fetchThird (l : n ≤ d) (x y z : Fin n) (s a b t : Bits) (r : Bank) :
    Walk d 0 more 1 (window (true::packetWord (point z) s) (point x) (point y) [] a b t r)
      (window s (point y) (point z) [] a b (traceEdge x y z t) r) := by
  have u := fetchAt (i:=0) (j:=3)
    (F:=fun U V => window U (point x) (point y) V a b t r)
    ⟨fun v => ⟨[],point x::point y::v::a::b::[]::[]::[]::t::r,rfl,fun _ => rfl⟩,
     fun u => ⟨[u,point x,point y],a::b::[]::[]::[]::t::r,rfl,fun _ => rfl⟩⟩
    (point z) s (pointLen l z)
  exact once [] (packetWord (point z) s) (point x::point y::[]::a::b::[]::[]::[]::t::r)
    (u.next (walkEdgeOk l x y z s a b t r))

theorem windowPath (l : n ≤ d) (x y a b : Fin n) (g : Group n) (t : Bits) (r : Bank) :
    ∃ i j u, Walk d 0 more g.length
      (window (points g) (point x) (point y) [] (point a) (point b) t r)
      (window [false] (point i) (point j) [] (point a) (point b) u r) ∧
      back (circle x y (g++[a,b])) t = back (circle i j [a,b]) u := by
  induction g generalizing x y t with
  | nil => exact ⟨x,y,t,Walk.nil _ _ _ _,rfl⟩
  | cons z g ih =>
    cases ih y z (traceEdge x y z t) with
    | intro i q => cases q with
      | intro j q => cases q with
        | intro u q =>
          have k := (fetchThird l x y z (points g) (point a) (point b) t r).append q.left
          rw [Nat.succ_add,Nat.zero_add] at k
          exact ⟨i,j,u,k,q.right⟩
#print axioms fetchThird
#print axioms windowPath
end SatReview.Gen.Hist.VM.Forge

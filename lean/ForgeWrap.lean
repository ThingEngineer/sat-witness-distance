import ForgeCircle
namespace SatReview.Gen.Hist.VM.Forge
open Names Iso Aff Selector Schedule Query
variable {n d : Nat}
def firstEnd := spill 4 6 ;; fetch 6 3 ;; wipe 4
def nextEnd := spill 5 6 ;; fetch 6 3 ;; wipe 5
def releaseEnds := wipe 1 ;; wipe 2
def wrap := firstEnd ;; walkEdge ;; nextEnd ;; walkEdge ;; releaseEnds
theorem firstEndOk (l : n ≤ d) (x y a b : Fin n) (r : Bank) :
    Good d firstEnd ([]::point x::point y::[]::point a::point b::[]::r)
      ([]::point x::point y::point a::[]::point b::[]::r) := by
  exact (saveAt (i:=4) (j:=6) (F:=fun U V => []::(point x)::(point y)::[]::U::(point b)::V::r) ⟨fun V => ⟨[[],(point x),(point y),[]],(point b)::V::r,rfl,fun _ => rfl⟩,fun U => ⟨[[],(point x),(point y),[],U,(point b)],r,rfl,fun _ => rfl⟩⟩ (point a) [] (pointLen l a)).next (
    (fetchAt (i:=6) (j:=3) (F:=fun U V => []::(point x)::(point y)::V::(point a)::(point b)::U::r) ⟨fun V => ⟨[[],(point x),(point y),V,(point a),(point b)],r,rfl,fun _ => rfl⟩,fun U => ⟨[[],(point x),(point y)],(point a)::(point b)::U::r,rfl,fun _ => rfl⟩⟩ (point a) [] (pointLen l a)).next (
    clearAt [[],(point x),(point y),(point a)] (point a) ((point b)::[]::r) (pointLen l a)))
theorem nextEndOk (l : n ≤ d) (y a b : Fin n) (r : Bank) :
    Good d nextEnd ([]::point y::point a::[]::[]::point b::[]::r)
      ([]::point y::point a::point b::[]::[]::[]::r) := by
  exact (saveAt (i:=5) (j:=6) (F:=fun U V => []::(point y)::(point a)::[]::[]::U::V::r) ⟨fun V => ⟨[[],(point y),(point a),[],[]],V::r,rfl,fun _ => rfl⟩,fun U => ⟨[[],(point y),(point a),[],[],U],r,rfl,fun _ => rfl⟩⟩ (point b) [] (pointLen l b)).next (
    (fetchAt (i:=6) (j:=3) (F:=fun U V => []::(point y)::(point a)::V::[]::(point b)::U::r) ⟨fun V => ⟨[[],(point y),(point a),V,[],(point b)],r,rfl,fun _ => rfl⟩,fun U => ⟨[[],(point y),(point a)],[]::(point b)::U::r,rfl,fun _ => rfl⟩⟩ (point b) [] (pointLen l b)).next (
    clearAt [[],(point y),(point a),(point b),[]] (point b) ([]::r) (pointLen l b)))
theorem releaseOk (l : n ≤ d) (a b : Fin n) (r : Bank) :
    Good d releaseEnds ([]::point a::point b::r) ([]::[]::[]::r) := by
  exact (clearAt [[]] (point a) ((point b)::r) (pointLen l a)).next (
    clearAt [[],[]] (point b) (r) (pointLen l b))

theorem wrapOk (l : n ≤ d) (x y a b : Fin n) (t : Bits) (r : Bank) :
    Good d wrap (window [] (point x) (point y) [] (point a) (point b) t r)
      (desk [] (back (circle x y [a,b]) t) r) := by
  let u := traceEdge x y a t
  let w := traceEdge y a b u
  have p := firstEndOk l x y a b ([]::[]::t::r)
  have q := walkEdgeOk l x y a [] [] (point b) t r
  have e := nextEndOk l y a b ([]::[]::u::r)
  have f := walkEdgeOk l y a b [] [] [] u r
  exact p.next (q.next (e.next (f.next
    (releaseOk l a b ([]::[]::[]::[]::[]::[]::w::r)))))
#print axioms firstEndOk
#print axioms nextEndOk
#print axioms releaseOk
#print axioms wrapOk
end SatReview.Gen.Hist.VM.Forge

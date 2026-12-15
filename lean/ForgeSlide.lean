import ForgeArc
namespace SatReview.Gen.Hist.VM.Forge
open Names Iso Aff Selector Schedule Query
def slide := wipe 1 ;; spill 2 6 ;; fetch 6 1 ;; wipe 2 ;; spill 3 6 ;; fetch 6 2 ;; wipe 3
theorem slideOk {n d : Nat} (l : n ≤ d) (x y z : Fin n) (s a b : Bits) (r : Bank) :
    Good d slide (s::point x::point y::point z::a::b::[]::r)
      (s::point y::point z::[]::a::b::[]::r) := by
  exact (clearAt [s] (point x) ((point y)::(point z)::a::b::[]::r) (pointLen l x)).next (
    (saveAt (i:=2) (j:=6) (F:=fun U V => s::[]::U::(point z)::a::b::V::r) ⟨fun V => ⟨[s,[]],(point z)::a::b::V::r,rfl,fun _ => rfl⟩,fun U => ⟨[s,[],U,(point z),a,b],r,rfl,fun _ => rfl⟩⟩ (point y) [] (pointLen l y)).next (
    (fetchAt (i:=6) (j:=1) (F:=fun U V => s::V::(point y)::(point z)::a::b::U::r) ⟨fun V => ⟨[s,V,(point y),(point z),a,b],r,rfl,fun _ => rfl⟩,fun U => ⟨[s],(point y)::(point z)::a::b::U::r,rfl,fun _ => rfl⟩⟩ (point y) [] (pointLen l y)).next (
    (clearAt [s,(point y)] (point y) ((point z)::a::b::[]::r) (pointLen l y)).next (
    (saveAt (i:=3) (j:=6) (F:=fun U V => s::(point y)::[]::U::a::b::V::r) ⟨fun V => ⟨[s,(point y),[]],a::b::V::r,rfl,fun _ => rfl⟩,fun U => ⟨[s,(point y),[],U,a,b],r,rfl,fun _ => rfl⟩⟩ (point z) [] (pointLen l z)).next (
    (fetchAt (i:=6) (j:=2) (F:=fun U V => s::(point y)::V::(point z)::a::b::U::r) ⟨fun V => ⟨[s,(point y),V,(point z),a,b],r,rfl,fun _ => rfl⟩,fun U => ⟨[s,(point y)],(point z)::a::b::U::r,rfl,fun _ => rfl⟩⟩ (point z) [] (pointLen l z)).next (
    clearAt [s,(point y),(point z)] (point z) (a::b::[]::r) (pointLen l z)))))))

def walkEdge := both ;; slide
theorem walkEdgeOk {n d : Nat} (l : n ≤ d) (x y z : Fin n) (s a b t : Bits) (r : Bank) :
    Good d walkEdge (window s (point x) (point y) (point z) a b t r)
      (window s (point y) (point z) [] a b (traceEdge x y z t) r) :=
  (bothOk l x y z s a b t r).next (slideOk l x y z s a b ([]::[]::traceEdge x y z t::r))
#print axioms slideOk
#print axioms walkEdgeOk
end SatReview.Gen.Hist.VM.Forge

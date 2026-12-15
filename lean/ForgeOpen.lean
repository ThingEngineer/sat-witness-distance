import ForgeWrap
namespace SatReview.Gen.Hist.VM.Forge
open Names Iso Aff Selector Schedule Query
variable {n d : Nat}
def bookmark := spill 1 6 ;; fetch 6 4 ;; spill 2 6 ;; fetch 6 5
theorem firstPoint (l : n ≤ d) (a : Fin n) (s : Bits) (r : Bank) :
    Good d (fetch 0 1) (packetWord (point a) s::[]::r) (s::point a::r) := by
  exact fetchAt (i:=0) (j:=1) (F:=fun U V => U::V::r) ⟨fun V => ⟨[],V::r,rfl,fun _ => rfl⟩,fun U => ⟨[U],r,rfl,fun _ => rfl⟩⟩ (point a) s (pointLen l a)

theorem secondPoint (l : n ≤ d) (a b : Fin n) (s : Bits) (r : Bank) :
    Good d (fetch 0 2) (packetWord (point b) s::point a::[]::r) (s::point a::point b::r) := by
  exact fetchAt (i:=0) (j:=2) (F:=fun U V => U::(point a)::V::r) ⟨fun V => ⟨[],(point a)::V::r,rfl,fun _ => rfl⟩,fun U => ⟨[U,(point a)],r,rfl,fun _ => rfl⟩⟩ (point b) s (pointLen l b)

theorem bookmarkOk (l : n ≤ d) (a b : Fin n) (s : Bits) (r : Bank) :
    Good d bookmark (s::point a::point b::[]::[]::[]::[]::r)
      (s::point a::point b::[]::point a::point b::[]::r) := by
  exact (saveAt (i:=1) (j:=6) (F:=fun U V => s::U::(point b)::[]::[]::[]::V::r) ⟨fun V => ⟨[s],(point b)::[]::[]::[]::V::r,rfl,fun _ => rfl⟩,fun U => ⟨[s,U,(point b),[],[],[]],r,rfl,fun _ => rfl⟩⟩ (point a) [] (pointLen l a)).next (
    (fetchAt (i:=6) (j:=4) (F:=fun U V => s::(point a)::(point b)::[]::V::[]::U::r) ⟨fun V => ⟨[s,(point a),(point b),[],V,[]],r,rfl,fun _ => rfl⟩,fun U => ⟨[s,(point a),(point b),[]],[]::U::r,rfl,fun _ => rfl⟩⟩ (point a) [] (pointLen l a)).next (
    (saveAt (i:=2) (j:=6) (F:=fun U V => s::(point a)::U::[]::(point a)::[]::V::r) ⟨fun V => ⟨[s,(point a)],[]::(point a)::[]::V::r,rfl,fun _ => rfl⟩,fun U => ⟨[s,(point a),U,[],(point a),[]],r,rfl,fun _ => rfl⟩⟩ (point b) [] (pointLen l b)).next (
    fetchAt (i:=6) (j:=5) (F:=fun U V => s::(point a)::(point b)::[]::(point a)::V::U::r) ⟨fun V => ⟨[s,(point a),(point b),[],(point a),V],r,rfl,fun _ => rfl⟩,fun U => ⟨[s,(point a),(point b),[],(point a)],U::r,rfl,fun _ => rfl⟩⟩ (point b) [] (pointLen l b))))

def restCode := fetch 0 2 ;; bookmark ;; each 0 more ;; wrap
theorem restOk (l : n ≤ d) (a b : Fin n) (g : Group n) (k : g.length ≤ d)
    (t : Bits) (r : Bank) :
    Good d restCode (window (packetWord (point b) (points g)) (point a) [] [] [] [] t r)
      (desk [] (back (circle a b (g++[a,b])) t) r) := by
  have p := secondPoint l a b (points g) ([]::[]::[]::[]::[]::[]::t::r)
  have q := bookmarkOk l a b (points g) ([]::[]::t::r)
  cases windowPath l a b a b g t r with
  | intro i u => cases u with
    | intro j u => cases u with
      | intro z u =>
        have w := Walk.exit [] [] (point i::point j::[]::point a::point b::[]::[]::[]::z::r) u.left k
        rw [u.right]
        exact p.next (q.next (w.next (wrapOk l i j a b z r)))
#print axioms firstPoint
#print axioms secondPoint
#print axioms bookmarkOk
#print axioms restOk
end SatReview.Gen.Hist.VM.Forge

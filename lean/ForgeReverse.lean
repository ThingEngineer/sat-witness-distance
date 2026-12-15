import ForgeReturn
namespace SatReview.Gen.Hist.VM.Forge
open Names Iso Aff Selector Schedule Query
variable {n d : Nat}
def turn := fetch 4 2 ;; spill 2 0 ;; put 0 true ;; wipe 2
theorem turnOne (l : n ≤ d) (x : Fin n) (s u : Bits) (r : Bank) :
    Walk d 4 turn 1 (u::[]::[]::[]::token (point x) s::r)
      (token (point x) u::[]::[]::[]::s::r) := by
  apply once [u,[],[],[]] (packetWord (point x) s) r
  exact (fetchAt (i:=4) (j:=2) (F:=fun U V => u::[]::V::[]::U::r) ⟨fun V => ⟨[u,[],V,[]],r,rfl,fun _ => rfl⟩,fun U => ⟨[u,[]],[]::U::r,rfl,fun _ => rfl⟩⟩ (point x) s (pointLen l x)).next (
    (saveAt (i:=2) (j:=0) (F:=fun U V => V::[]::U::[]::s::r) ⟨fun V => ⟨[V,[]],[]::s::r,rfl,fun _ => rfl⟩,fun U => ⟨[],[]::U::[]::s::r,rfl,fun _ => rfl⟩⟩ (point x) u (pointLen l x)).next (
    (write d [] (packetWord (point x) u) ([]::(point x)::[]::s::r) true).next (
    clearAt [(true::(packetWord (point x) u)),[]] (point x) ([]::s::r) (pointLen l x))))

theorem turnAll (l : n ≤ d) (g u : Group n) (r : Bank) :
    Walk d 4 turn g.length (points u::[]::[]::[]::points g::r)
      (points (List.reverseAux g u)::[]::[]::[]::[false]::r) := by
  induction g generalizing u with
  | nil => exact Walk.nil _ _ _ _
  | cons a g ih =>
    have t := (turnOne l a (points g) (points u) r).append (ih (a::u))
    rw [Nat.succ_add,Nat.zero_add] at t
    exact t

def orient := put 0 false ;; each 4 turn
theorem orientOk (l : n ≤ d) (g : Group n) (h : g.length ≤ d) (t : Bits) (r : Bank) :
    Good d orient (window [] [] [] [] (points g) [] t r)
      (groupBank (points g.reverse) t r) := by
  let z := []::[]::[]::[]::t::r
  have p := write d [] [] ([]::[]::[]::points g::z) false
  exact p.next (Walk.exit [points g.reverse,[],[],[]] [] z (turnAll l g [] z) h)
#print axioms turnOne
#print axioms turnAll
#print axioms orientOk
end SatReview.Gen.Hist.VM.Forge

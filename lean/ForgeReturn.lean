import ForgeSweep
namespace SatReview.Gen.Hist.VM.Forge
open Names Iso Aff Selector Schedule Query
def returnKey := fetch 5 2 ;; spill 2 11 ;; put 11 true ;; wipe 2
theorem returnOne {d : Nat} (b g u t m e j : Bits) (r : Bank) (h : b.length ≤ d) :
    Walk d 5 returnKey 1 (table [] [] [] g (token b u) t m e j r)
      (table [] [] [] g u t m (token b e) j r) := by
  apply once [[],[],[],[],g] (packetWord b u) ([]::[]::[]::t::m::e::j::r)
  exact (fetchAt (i:=5) (j:=2) (F:=fun U V => []::[]::V::[]::g::U::[]::[]::[]::t::m::e::j::r) ⟨fun V => ⟨[[],[],V,[],g],[]::[]::[]::t::m::e::j::r,rfl,fun _ => rfl⟩,fun U => ⟨[[],[]],[]::g::U::[]::[]::[]::t::m::e::j::r,rfl,fun _ => rfl⟩⟩ b u h).next (
    (saveAt (i:=2) (j:=11) (F:=fun U V => []::[]::U::[]::g::u::[]::[]::[]::t::m::V::j::r) ⟨fun V => ⟨[[],[]],[]::g::u::[]::[]::[]::t::m::V::j::r,rfl,fun _ => rfl⟩,fun U => ⟨[[],[],U,[],g,u,[],[],[],t,m],j::r,rfl,fun _ => rfl⟩⟩ b e h).next (
    (write d [[],[],b,[],g,u,[],[],[],t,m] (packetWord b e) (j::r) true).next (
    clearAt [[],[]] b ([]::g::u::[]::[]::[]::t::m::(true::(packetWord b e))::j::r) h)))

theorem returnAll {d n : Nat} (es : List (Entry n)) (h : keysFit es d)
    (g u t m j : Bits) (r : Bank) :
    Walk d 5 returnKey es.length (table [] [] [] g (keyTemp es u) t m [false] j r)
      (table [] [] [] g u t m (keyData es) j r) := by
  induction es generalizing u with
  | nil => exact Walk.nil _ _ _ _
  | cons a es ih =>
    let b := binary (key a.fst)
    have v : b.length ≤ d := Nat.le_trans (binSize _) (Nat.le_of_lt (h a (List.Mem.head _)))
    exact (ih (fun x k => h x (List.Mem.tail _ k)) (token b u)).append
      (returnOne b g u t m (keyData es) j r v)
#print axioms returnOne
#print axioms returnAll
end SatReview.Gen.Hist.VM.Forge

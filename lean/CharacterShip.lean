import CharacterCounter
namespace SatReview.Gen.Hist.VM.Character
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def Ship := spill 0 7 ;; wipe 0 ;; spill 4 7 ;; put 7 true
theorem ShipOk {d : Nat} (w y a s : Bits) (r : Bank)
    (l : w.length ≤ d) (m : y.length ≤ d) :
    Good d Ship (w::[]::[]::[]::y::[]::a::s::r)
      ([]::[]::[]::[]::y::[]::a::(true::(packetWord y (packetWord w s)))::r) := by
  have h0 := saveAt (i:=0) (j:=7) (F:=fun U V => U::[]::[]::[]::y::[]::a::V::r)
    ⟨fun V => ⟨[],[]::[]::[]::y::[]::a::V::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[U,[],[],[],y,[],a],r,rfl,fun _ => rfl⟩⟩ (w) (s) (l)
  have h1 := clearAt [] (w) ([]::[]::[]::y::[]::a::(packetWord w s)::r) (l)
  have h2 := saveAt (i:=4) (j:=7) (F:=fun U V => []::[]::[]::[]::U::[]::a::V::r)
    ⟨fun V => ⟨[[],[],[],[]],[]::a::V::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[],[],[],U,[],a],r,rfl,fun _ => rfl⟩⟩ (y) ((packetWord w s)) (m)
  have h3 := write d [[],[],[],[],y,[],a] ((packetWord y (packetWord w s))) (r) true
  exact h0.next (h1.next (h2.next (h3)))
#print axioms ShipOk
end SatReview.Gen.Hist.VM.Character

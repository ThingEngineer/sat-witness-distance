import MatrixMachine
namespace SatReview.Gen.Hist.VM.Columns
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def Turn := fetch 2 3 ;; spill 3 4 ;; put 4 true ;; wipe 3
theorem TurnOk {d : Nat} (g i k s v : Bits) (r : Bank)
    (p : k.length ≤ d) :
    Good d Turn (g::i::(packetWord k s)::[]::v::r)
      (g::i::s::[]::(true::(packetWord k v))::r) := by
  have h0 := fetchAt (i:=2) (j:=3) (F:=fun U V => g::i::U::V::v::r)
    ⟨fun V => ⟨[g,i],V::v::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i,U],v::r,rfl,fun _ => rfl⟩⟩ (k) (s) (p)
  have h1 := saveAt (i:=3) (j:=4) (F:=fun U V => g::i::s::U::V::r)
    ⟨fun V => ⟨[g,i,s],V::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i,s,U],r,rfl,fun _ => rfl⟩⟩ (k) (v) (p)
  have h2 := write d [g,i,s,k] ((packetWord k v)) (r) true
  have h3 := clearAt [g,i,s] (k) ((true::(packetWord k v))::r) (p)
  exact h0.next (h1.next (h2.next (h3)))
#print axioms TurnOk
end SatReview.Gen.Hist.VM.Columns

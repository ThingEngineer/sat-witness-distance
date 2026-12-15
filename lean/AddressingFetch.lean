import AddressingDevice
namespace SatReview.Gen.Hist.VM.Addressing
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def Fetch := eat 4 ;; fetch 4 3 ;; spill 3 2 ;; put 2 true ;; wipe 3
theorem FetchOk {d : Nat} (g i v x s : Bits) (r : Bank)
    (p : x.length ≤ d) :
    Good d Fetch (g::i::v::[]::(token x s)::r)
      (g::i::(true::(packetWord x v))::[]::s::r) := by
  have h0 := dropBit d [g,i,v,[]] ((packetWord x s)) (r) true
  have h1 := fetchAt (i:=4) (j:=3) (F:=fun U V => g::i::v::V::U::r)
    ⟨fun V => ⟨[g,i,v,V],r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i,v],U::r,rfl,fun _ => rfl⟩⟩ (x) (s) (p)
  have h2 := saveAt (i:=3) (j:=2) (F:=fun U V => g::i::V::U::s::r)
    ⟨fun V => ⟨[g,i,V],s::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i],U::s::r,rfl,fun _ => rfl⟩⟩ (x) (v) (p)
  have h3 := write d [g,i] ((packetWord x v)) (x::s::r) true
  have h4 := clearAt [g,i,(true::(packetWord x v))] (x) (s::r) (p)
  exact h0.next (h1.next (h2.next (h3.next (h4))))
#print axioms FetchOk
end SatReview.Gen.Hist.VM.Addressing

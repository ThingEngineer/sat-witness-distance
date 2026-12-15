import SpliceTrim
namespace SatReview.Gen.Hist.VM.Splice
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial
def Take := fetch 0 8 ;; spill 8 2 ;; wipe 8 ;; put 6 true
theorem TakeOk {d : Nat} (b u w k t x xs : Bits) (r : Bank)
    (hx : x.length ≤ d) :
    Good d Take (packetWord x xs::b::u::[]::w::[]::k::t::[]::r)
      (xs::b::packetWord (x) (u)::[]::w::[]::(true::k)::t::[]::r) := by
  have h0 := fetchAt (i:=0) (j:=8) (F:=fun U V => U::b::u::[]::w::[]::k::t::V::r)
    ⟨fun V => ⟨[],b::u::[]::w::[]::k::t::V::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[U,b,u,[],w,[],k,t],r,rfl,fun _ => rfl⟩⟩ (x) (xs) (hx)
  have h1 := saveAt (i:=8) (j:=2) (F:=fun U V => xs::b::V::[]::w::[]::k::t::U::r)
    ⟨fun V => ⟨[xs,b,V,[],w,[],k,t],r,rfl,fun _ => rfl⟩,
     fun U => ⟨[xs,b],[]::w::[]::k::t::U::r,rfl,fun _ => rfl⟩⟩ (x) (u) (hx)
  have h2 := clearAt [xs,b,packetWord (x) (u),[],w,[],k,t] (x) (r) (hx)
  have h3 := write d [xs,b,packetWord (x) (u),[],w,[]] (k) (t::[]::r) true
  exact h0.next (h1.next (h2.next (h3)))
#print axioms TakeOk
end SatReview.Gen.Hist.VM.Splice

import ReplayMove
namespace SatReview.Gen.Hist.VM.Replay
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def Take := fetch 14 2 ;; spill 2 11 ;; wipe 2 ;; put 10 true
theorem TakeOk {d : Nat} (g i z o t a v u : Bits) (r : Bank)
    (hv : v.length ≤ d) :
    Good d Take (g::i::[]::[]::z::o::[]::[]::[]::[]::t::a::[]::[]::packetWord v u::r)
      (g::i::[]::[]::z::o::[]::[]::[]::[]::(true::t)::packetWord (v) (a)::[]::[]::u::r) := by
  have h0 := fetchAt (i:=14) (j:=2) (F:=fun U V => g::i::V::[]::z::o::[]::[]::[]::[]::t::a::[]::[]::U::r)
    ⟨fun V => ⟨[g,i,V,[],z,o,[],[],[],[],t,a,[],[]],r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i],[]::z::o::[]::[]::[]::[]::t::a::[]::[]::U::r,rfl,fun _ => rfl⟩⟩ (v) (u) (hv)
  have h1 := saveAt (i:=2) (j:=11) (F:=fun U V => g::i::U::[]::z::o::[]::[]::[]::[]::t::V::[]::[]::u::r)
    ⟨fun V => ⟨[g,i],[]::z::o::[]::[]::[]::[]::t::V::[]::[]::u::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i,U,[],z,o,[],[],[],[],t],[]::[]::u::r,rfl,fun _ => rfl⟩⟩ (v) (a) (hv)
  have h2 := clearAt [g,i] (v) ([]::z::o::[]::[]::[]::[]::t::packetWord (v) (a)::[]::[]::u::r) (hv)
  have h3 := write d [g,i,[],[],z,o,[],[],[],[]] (t) (packetWord (v) (a)::[]::[]::u::r) true
  exact h0.next (h1.next (h2.next (h3)))
#print axioms TakeOk
end SatReview.Gen.Hist.VM.Replay

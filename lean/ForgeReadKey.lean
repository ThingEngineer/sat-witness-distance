import ForgeGrouping
namespace SatReview.Gen.Hist.VM.Forge
open Names Iso Aff Selector Schedule Query
def table (f i b g u t m e j : Bits) (r : Bank) :=
  f::i::b::[]::g::u::[]::[]::[]::t::m::e::j::r
def token (a s : Bits) := true::packetWord a s
variable {d : Nat} (i b g u t m e j : Bits) (r : Bank)

theorem loadKey (h : b.length ≤ d) :
    Good d (fetch 11 2) (table [] i [] g u t m (packetWord b e) j r)
      (table [] i b g u t m e j r) := by
  exact fetchAt (i:=11) (j:=2) (F:=fun U V => []::i::V::[]::g::u::[]::[]::[]::t::m::U::j::r) ⟨fun V => ⟨[[],i,V,[],g,u,[],[],[],t,m],j::r,rfl,fun _ => rfl⟩,fun U => ⟨[[],i],[]::g::u::[]::[]::[]::t::m::U::j::r,rfl,fun _ => rfl⟩⟩ b e h

theorem compareKey (h : b.length ≤ d) (k : j.length ≤ d) :
    Good d (two 2 12) (table [] i b g u t m e j r)
      (table [witness b j] i b g u t m e j r) := by
  exact testAt (i:=1) (j:=11) (F:=fun U V => i::U::[]::g::u::[]::[]::[]::t::m::e::V::r) ⟨fun V => ⟨[i],[]::g::u::[]::[]::[]::t::m::e::V::r,rfl,fun _ => rfl⟩,fun U => ⟨[i,U,[],g,u,[],[],[],t,m,e],r,rfl,fun _ => rfl⟩⟩ b j [] h k

def parkKey := spill 2 5 ;; put 5 true ;; wipe 2
theorem parkKeyOk (h : b.length ≤ d) :
    Good d parkKey (table [] i b g u t m e j r)
      (table [] i [] g (token b u) t m e j r) := by
  exact (saveAt (i:=2) (j:=5) (F:=fun U V => []::i::U::[]::g::V::[]::[]::[]::t::m::e::j::r) ⟨fun V => ⟨[[],i],[]::g::V::[]::[]::[]::t::m::e::j::r,rfl,fun _ => rfl⟩,fun U => ⟨[[],i,U,[],g],[]::[]::[]::t::m::e::j::r,rfl,fun _ => rfl⟩⟩ b u h).next (
    (write d [[],i,b,[],g] (packetWord b u) ([]::[]::[]::t::m::e::j::r) true).next (
    clearAt [[],i] b ([]::g::(true::(packetWord b u))::[]::[]::[]::t::m::e::j::r) h))
#print axioms loadKey
#print axioms compareKey
#print axioms parkKeyOk
end SatReview.Gen.Hist.VM.Forge

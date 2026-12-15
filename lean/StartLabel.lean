import StartBoot
namespace SatReview.Gen.Hist.VM.Start
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit
def nameOne := simple 1 false true ;; spill 1 14 ;; put 14 true ;; advance 1 ;; put 13 true

theorem nameOneOk {d i : Nat} (hn : K (i+1) ≤ d) (g b s u m w : Bits) (r : Bank) :
    Good d nameOne (g::valKey i::[]::[]::[]::[]::[]::[]::[]::[]::b::s::u::m::w::r)
      (pushGate (.alloc (plain i)) g::valKey (i+1)::[]::[]::[]::[]::[]::[]::[]::[]::b::s::u::(true::m)::token (valKey i) w::r) := by
  have l := keyShort (earlier hn)
  let t := pushGate (.alloc (plain i)) g
  have h0 := simpleOk (i:=1) (r:=valKey i::[]::[]::[]::[]::[]::[]::[]::[]::b::s::u::m::w::r) (plain i) (g) false
    ⟨[],[]::[]::[]::[]::[]::[]::[]::[]::b::s::u::m::w::r,rfl,rfl⟩ (l)
  have h1 := saveAt (i:=1) (j:=14) (F:=fun U V => t::U::[]::[]::[]::[]::[]::[]::[]::[]::b::s::u::m::V::r)
    ⟨fun V => ⟨[t],[]::[]::[]::[]::[]::[]::[]::[]::b::s::u::m::V::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[t,U,[],[],[],[],[],[],[],[],b,s,u,m],r,rfl,fun _ => rfl⟩⟩ (valKey i) (w) (l)
  have h2 := write d [t,valKey i,[],[],[],[],[],[],[],[],b,s,u,m] (packetWord (valKey i) w) (r) true
  have h3 := advanceOk (i:=i) (hn) [t] ([]::[]::[]::[]::[]::[]::[]::[]::b::s::u::m::token (valKey i) w::r)
  have h4 := write d [t,valKey (i+1),[],[],[],[],[],[],[],[],b,s,u] (m) (token (valKey i) w::r) true
  exact h0.next (h1.next (h2.next (h3.next (h4))))

def nameHead (j : Nat) (g b : Bits) : Bank :=
  [tape (labels j) g,valKey (j+1),[],[],[],[],[],[],[],[],b]

theorem nameStep {d j : Nat} (h : K (j+2) ≤ d) (g b s u : Bits) (r : Bank) :
    Forge.Walk d 11 nameOne 1 (building j g b (true::s) u r)
      (building (j+1) g b s u r) := by
  let t := u::markers j [false]::backwards j::r
  have z := nameOneOk h (tape (labels j) g) b s u (markers j [false]) (backwards j) r
  rw [building,building,labels,tapeJoin,backwardsStep]
  exact Forge.once (nameHead j g b) s t z
#print axioms nameOneOk
#print axioms nameStep
end SatReview.Gen.Hist.VM.Start

import MaskPass
namespace SatReview.Gen.Hist.VM.Mask
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Grove SatReview.Gen.Hist.VM.Canopy
def restoreSign (b : Bool) := fetch 6 2 ;; spill 2 5 ;; wipe 2 ;; put 5 b ;; put 7 true
def reverseItem := Forge.fork 6 restoreSign

theorem restoreSignOk {d : Nat} (x : Aux) (i : Nat) (g u v m s : Bits) (r : Bank)
    (hx : short d x) :
    Good d (restoreSign x.pos) (g::evenKey i::[]::[]::[]::u::packetWord (keyA x) v::m::s::r) (g::evenKey i::[]::[]::[]::(x.pos::packetWord (keyA x) (u))::v::(true::m)::s::r) := by
  have h0 := fetchAt (i:=6) (j:=2) (F:=fun U V => g::evenKey i::V::[]::[]::u::U::m::s::r)
    ⟨fun V => ⟨[g,evenKey i,V,[],[],u],m::s::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,evenKey i],[]::[]::u::U::m::s::r,rfl,fun _ => rfl⟩⟩ (keyA x) (v) (hx)
  have h1 := saveAt (i:=2) (j:=5) (F:=fun U V => g::evenKey i::U::[]::[]::V::v::m::s::r)
    ⟨fun V => ⟨[g,evenKey i],[]::[]::V::v::m::s::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,evenKey i,U,[],[]],v::m::s::r,rfl,fun _ => rfl⟩⟩ (keyA x) (u) (hx)
  have h2 := clearAt [g,evenKey i] (keyA x) ([]::[]::packetWord (keyA x) (u)::v::m::s::r) (hx)
  have h3 := write d [g,evenKey i,[],[],[]] (packetWord (keyA x) (u)) (v::m::s::r) x.pos
  have h4 := write d [g,evenKey i,[],[],[],(x.pos::packetWord (keyA x) (u)),v] (m) (s::r) true
  exact h0.next (h1.next (h2.next (h3.next (h4))))

theorem signedBack {d : Nat} (x : Aux) (h : short d x)
    (i : Nat) (g u v m s : Bits) (r : Bank) :
    Forge.Walk d 8 reverseItem 1 (station g i u (signal x v) ++ (m::(true::s)::r))
      (station g i (signal x u) v ++ ((true::m)::s::r)) :=
  once (station g i u (signal x v) ++ [m]) s r
    (chooseBit [g,evenKey i,[],[],[],u] (packetWord (keyA x) v)
      (m::s::r) x.pos restoreSign (restoreSignOk x i g u v m s r h))
#print axioms restoreSignOk
#print axioms signedBack
end SatReview.Gen.Hist.VM.Mask

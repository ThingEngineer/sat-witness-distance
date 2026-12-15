import SocketRestore6
namespace SatReview.Gen.Hist.VM.Socket
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Grove SatReview.Gen.Hist.VM.Canopy SatReview.Gen.Hist.VM.Mask SatReview.Gen.Hist.VM.Roster
def rack (g i a b m t s u c h v y w : Bits) : Bank :=
  [g,i,[],[],[],a,b,m,[],[],t,s,[],u,c,h,v,[],y,w]

def pullOut := Forge.fork 13 move6
def pullIn := Forge.fork 13 move5

theorem pullOutOk {d : Nat} (x : Aux) (g i a b m t s u c h v y w : Bits) (r : Bank)
    (hx : short d x) :
    Forge.Walk d 11 pullOut 1
      (rack g i a b m t (true::s) (signal x u) c h v y w ++ r)
      (rack g i a (signal x b) (true::m) t s u c h v y w ++ r) := by
  let p := [g,i,[],[],[],a,b,m,[],[],t]
  have b0 := chooseBit (p++[s,[]]) (packetWord (keyA x) u)
    (c::h::v::[]::y::w::r) x.pos move6 (move6Ok x g i a b m t s u c h v y w r hx)
  exact once p s ([]::signal x u::c::h::v::[]::y::w::r) b0

theorem pullInOk {d : Nat} (x : Aux) (g i a b m t s u c h v y w : Bits) (r : Bank)
    (hx : short d x) :
    Forge.Walk d 15 pullIn 1
      (rack g i a b m t s (signal x u) c (true::h) v y w ++ r)
      (rack g i (signal x a) b m t s u c h v y w ++ r) := by
  let p := [g,i,[],[],[],a,b,m,[],[],t,s,[]]
  have b0 := chooseBit p (packetWord (keyA x) u) (c::h::v::[]::y::w::r)
    x.pos move5 (move5Ok x g i a b m t s u c h v y w r hx)
  exact once (p++[signal x u,c]) h (v::[]::y::w::r) b0
#print axioms pullOutOk
#print axioms pullInOk
end SatReview.Gen.Hist.VM.Socket

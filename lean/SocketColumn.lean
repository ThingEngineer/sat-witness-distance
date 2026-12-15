import SocketSave
namespace SatReview.Gen.Hist.VM.Socket
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Grove SatReview.Gen.Hist.VM.Canopy SatReview.Gen.Hist.VM.Mask SatReview.Gen.Hist.VM.Roster
def both (p q : Bool) := Right ;; connectBits p q ;; storeWire
def halfLink (p : Bool) := Left ;; Forge.fork 6 (both p)
def putPort := Address ;; Forge.fork 5 halfLink

def panel (g : Bits) (i : Nat) (u v : Bits) : Bank := [g,valKey i,[],[],[],u,v]
def tail (t c b y w : Bits) (r : Bank) := t::[]::[]::[]::c::[]::b::[]::y::w::r

theorem putPortOk {d i : Nat} (x y : Aux) (a : Wire)
    (hx : short d x) (hy : short d y) (ha : Trial.Fits d a) (hi : K (i+1) ≤ d)
    (g u v m o t c b s w : Bits) (r : Bank) :
    Forge.Walk d 7 putPort 1
      (panel g i (signal x u) (signal y v) ++
        ((true::m)::o::[]::tail t c b s (packetWord (digitsOf a) w) r))
      (panel (tape (triple a x y i) g) (i+1) u v ++
        (m::packetWord (valKey i) o::[]::tail t c b s w r)) := by
  let z := tail t c b s w r
  have p := AddressOk i a g (signal x u) (signal y v) m o t c b s w r ha.right
  have f := LeftOk i x a g u (signal y v) m o z hx
  have k := RightOk i x y a g u v m o z hy
  have j := connectOk x y a hx hy ha (Start.earlier hi) g u v m o z
  have q := storeWireOk x y a hx hy ha.right hi (tape (triple a x y i) g) u v m o z
  have last := chooseBit [g,valKey i,keyA x,[],[],u] (packetWord (keyA y) v)
    (m::o::digitsOf a::z) y.pos (both x.pos) (k.next (j.next q))
  have first := chooseBit [g,valKey i,[],[],[]] (packetWord (keyA x) u)
    (signal y v::m::o::digitsOf a::z) x.pos halfLink (f.next last)
  exact once (panel g i (signal x u) (signal y v)) m
    (o::[]::tail t c b s (packetWord (digitsOf a) w) r) (p.next first)
#print axioms putPortOk
end SatReview.Gen.Hist.VM.Socket

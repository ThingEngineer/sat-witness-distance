import TrialPick
namespace SatReview.Gen.Hist.VM.Trial
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start
def loadBoth := fetch 12 3 ;; fetch 14 6
theorem loadBothOk {d : Nat} (x y : Wire) (g i c z o t u xs ys : Bits) (r : Bank)
    (hx : (digitsOf x).length ≤ d) (hy : (digitsOf y).length ≤ d) :
    Good d loadBoth (g::i::c::[]::z::o::[]::[]::[]::[]::t::u::packetWord (digitsOf x) xs::[]::packetWord (digitsOf y) ys::r)
      (g::i::c::digitsOf x::z::o::digitsOf y::[]::[]::[]::t::u::xs::[]::ys::r) := by
  have h0 := fetchAt (i:=12) (j:=3) (F:=fun U V => g::i::c::V::z::o::[]::[]::[]::[]::t::u::U::[]::packetWord (digitsOf y) ys::r)
    ⟨fun V => ⟨[g,i,c,V,z,o,[],[],[],[],t,u],[]::packetWord (digitsOf y) ys::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i,c],z::o::[]::[]::[]::[]::t::u::U::[]::packetWord (digitsOf y) ys::r,rfl,fun _ => rfl⟩⟩ (digitsOf x) (xs) (hx)
  have h1 := fetchAt (i:=14) (j:=6) (F:=fun U V => g::i::c::digitsOf x::z::o::V::[]::[]::[]::t::u::xs::[]::U::r)
    ⟨fun V => ⟨[g,i,c,digitsOf x,z,o,V,[],[],[],t,u,xs,[]],r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i,c,digitsOf x,z,o],[]::[]::[]::t::u::xs::[]::U::r,rfl,fun _ => rfl⟩⟩ (digitsOf y) (ys) (hy)
  exact h0.next (h1)

def clearBoth := wipe 3 ;; wipe 6
theorem clearBothOk {d : Nat} (x y : Wire) (g i c z o t u xs ys : Bits) (r : Bank)
    (hx : (digitsOf x).length ≤ d) (hy : (digitsOf y).length ≤ d) :
    Good d clearBoth (g::i::c::digitsOf x::z::o::digitsOf y::[]::[]::[]::t::u::xs::[]::ys::r)
      (g::i::c::[]::z::o::[]::[]::[]::[]::t::u::xs::[]::ys::r) := by
  have h0 := clearAt [g,i,c] (digitsOf x) (z::o::digitsOf y::[]::[]::[]::t::u::xs::[]::ys::r) (hx)
  have h1 := clearAt [g,i,c,[],z,o] (digitsOf y) ([]::[]::[]::t::u::xs::[]::ys::r) (hy)
  exact h0.next (h1)
#print axioms loadBothOk
#print axioms clearBothOk
end SatReview.Gen.Hist.VM.Trial

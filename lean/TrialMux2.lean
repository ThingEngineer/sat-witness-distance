import TrialMux1
namespace SatReview.Gen.Hist.VM.Trial
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start
def muxC := binaryOp or2 7 8 true true ;; spill 1 11 ;; wipe 7 ;; wipe 8 ;; Start.advance 1
theorem muxCOk {d : Nat} (i : Nat) (c x y : Wire) (g z o t u : Bits) (r : Bank)
    (hn : K (i+3) ≤ d) :
    Good d muxC (g::valKey (i+2)::digitsOf c::digitsOf x::z::o::digitsOf y::valKey i::valKey (i+1)::[]::t::u::r)
      ((pushGate (.logic or2 (plain i) (plain (i+1)) (i+2)) g)::valKey (i+3)::digitsOf c::digitsOf x::z::o::digitsOf y::[]::[]::[]::t::packetWord (valKey (i+2)) (u)::r) := by
  let out := pushGate (.logic or2 (plain i) (plain (i+1)) (i+2)) g
  have hi := Start.earlier hn
  have h0 := binaryOk (i:=7) (j:=8) (r:=valKey (i+2)::digitsOf c::digitsOf x::z::o::digitsOf y::valKey i::valKey (i+1)::[]::t::u::r)
    or2 (plain i) (plain (i+1)) (i+2) (g)
    ⟨[valKey (i+2),digitsOf c,digitsOf x,z,o,digitsOf y],valKey (i+1)::[]::t::u::r,rfl,rfl⟩
    ⟨[valKey (i+2),digitsOf c,digitsOf x,z,o,digitsOf y,valKey i],[]::t::u::r,rfl,rfl⟩
    ⟨[],digitsOf c::digitsOf x::z::o::digitsOf y::valKey i::valKey (i+1)::[]::t::u::r,rfl,rfl⟩
    (keyShort (Start.earlier (Start.earlier hi))) (keyShort (Start.earlier hi)) (keyShort hi)
  have h1 := saveAt (i:=1) (j:=11) (F:=fun U V => out::U::digitsOf c::digitsOf x::z::o::digitsOf y::valKey i::valKey (i+1)::[]::t::V::r)
    ⟨fun V => ⟨[out],digitsOf c::digitsOf x::z::o::digitsOf y::valKey i::valKey (i+1)::[]::t::V::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[out,U,digitsOf c,digitsOf x,z,o,digitsOf y,valKey i,valKey (i+1),[],t],r,rfl,fun _ => rfl⟩⟩ (valKey (i+2)) (u) (keyShort hi)
  have h2 := clearAt [out,valKey (i+2),digitsOf c,digitsOf x,z,o,digitsOf y] (valKey i) (valKey (i+1)::[]::t::packetWord (valKey (i+2)) (u)::r) (keyShort (Start.earlier (Start.earlier hi)))
  have h3 := clearAt [out,valKey (i+2),digitsOf c,digitsOf x,z,o,digitsOf y,[]] (valKey (i+1)) ([]::t::packetWord (valKey (i+2)) (u)::r) (keyShort (Start.earlier hi))
  have h4 := advanceOk (i:=i+2) (hn) [out] (digitsOf c::digitsOf x::z::o::digitsOf y::[]::[]::[]::t::packetWord (valKey (i+2)) (u)::r)
  exact h0.next (h1.next (h2.next (h3.next (h4))))
#print axioms muxCOk
end SatReview.Gen.Hist.VM.Trial

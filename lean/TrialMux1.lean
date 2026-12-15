import TrialMux0
namespace SatReview.Gen.Hist.VM.Trial
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start
def muxB := binaryOp and2 2 6 false true ;; Start.twin 1 8 ;; Start.advance 1
theorem muxBOk {d : Nat} (i : Nat) (c x y : Wire) (g z o t u : Bits) (r : Bank)
    (hc : (digitsOf c).length ≤ d) (hy : (digitsOf y).length ≤ d)
    (hn : K (i+2) ≤ d) :
    Good d muxB (g::valKey (i+1)::digitsOf c::digitsOf x::z::o::digitsOf y::valKey i::[]::[]::t::u::r)
      ((pushGate (.logic and2 (neg (Start.high c)) (Start.high y) (i+1)) g)::valKey (i+2)::digitsOf c::digitsOf x::z::o::digitsOf y::valKey i::valKey (i+1)::[]::t::u::r) := by
  let out := pushGate (.logic and2 (neg (Start.high c)) (Start.high y) (i+1)) g
  have hi := Start.earlier hn
  have h0 := binaryOk (i:=2) (j:=6) (r:=valKey (i+1)::digitsOf c::digitsOf x::z::o::digitsOf y::valKey i::[]::[]::t::u::r)
    and2 (neg (Start.high c)) (Start.high y) (i+1) (g)
    ⟨[valKey (i+1)],digitsOf x::z::o::digitsOf y::valKey i::[]::[]::t::u::r,rfl,rfl⟩
    ⟨[valKey (i+1),digitsOf c,digitsOf x,z,o],valKey i::[]::[]::t::u::r,rfl,rfl⟩
    ⟨[],digitsOf c::digitsOf x::z::o::digitsOf y::valKey i::[]::[]::t::u::r,rfl,rfl⟩
    (hc) (hy) (keyShort hi)
  have h1 := twinOk (i:=0) (j:=7) (F:=fun U V => U::digitsOf c::digitsOf x::z::o::digitsOf y::valKey i::V::[]::t::u::r)
    ⟨fun V => ⟨[],digitsOf c::digitsOf x::z::o::digitsOf y::valKey i::V::[]::t::u::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[U,digitsOf c,digitsOf x,z,o,digitsOf y,valKey i],[]::t::u::r,rfl,fun _ => rfl⟩⟩
    (valKey (i+1)) (out) (keyShort hi)
  have h2 := advanceOk (i:=i+1) (hn) [out] (digitsOf c::digitsOf x::z::o::digitsOf y::valKey i::valKey (i+1)::[]::t::u::r)
  exact h0.next (h1.next (h2))
#print axioms muxBOk
end SatReview.Gen.Hist.VM.Trial

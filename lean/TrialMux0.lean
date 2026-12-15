import TrialAlign
namespace SatReview.Gen.Hist.VM.Trial
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start
def muxA := binaryOp and2 2 3 true true ;; Start.twin 1 7 ;; Start.advance 1
theorem muxAOk {d : Nat} (i : Nat) (c x y : Wire) (g z o t u : Bits) (r : Bank)
    (hc : (digitsOf c).length ≤ d) (hx : (digitsOf x).length ≤ d)
    (hn : K (i+1) ≤ d) :
    Good d muxA (g::valKey (i)::digitsOf c::digitsOf x::z::o::digitsOf y::[]::[]::[]::t::u::r)
      ((pushGate (.logic and2 (Start.high c) (Start.high x) (i)) g)::valKey (i+1)::digitsOf c::digitsOf x::z::o::digitsOf y::valKey (i)::[]::[]::t::u::r) := by
  let out := pushGate (.logic and2 (Start.high c) (Start.high x) (i)) g
  have hi := Start.earlier hn
  have h0 := binaryOk (i:=2) (j:=3) (r:=valKey (i)::digitsOf c::digitsOf x::z::o::digitsOf y::[]::[]::[]::t::u::r)
    and2 (Start.high c) (Start.high x) (i) (g)
    ⟨[valKey (i)],digitsOf x::z::o::digitsOf y::[]::[]::[]::t::u::r,rfl,rfl⟩
    ⟨[valKey (i),digitsOf c],z::o::digitsOf y::[]::[]::[]::t::u::r,rfl,rfl⟩
    ⟨[],digitsOf c::digitsOf x::z::o::digitsOf y::[]::[]::[]::t::u::r,rfl,rfl⟩
    (hc) (hx) (keyShort hi)
  have h1 := twinOk (i:=0) (j:=6) (F:=fun U V => U::digitsOf c::digitsOf x::z::o::digitsOf y::V::[]::[]::t::u::r)
    ⟨fun V => ⟨[],digitsOf c::digitsOf x::z::o::digitsOf y::V::[]::[]::t::u::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[U,digitsOf c,digitsOf x,z,o,digitsOf y],[]::[]::t::u::r,rfl,fun _ => rfl⟩⟩
    (valKey (i)) (out) (keyShort hi)
  have h2 := advanceOk (i:=i) (hn) [out] (digitsOf c::digitsOf x::z::o::digitsOf y::valKey (i)::[]::[]::t::u::r)
  exact h0.next (h1.next (h2))
#print axioms muxAOk
end SatReview.Gen.Hist.VM.Trial

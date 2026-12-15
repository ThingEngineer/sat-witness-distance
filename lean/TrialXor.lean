import TrialKeys
namespace SatReview.Gen.Hist.VM.Trial
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start
def lowXor (sub : Bool) := binaryOp xor2 3 6 true (!sub) ;; Start.twin 1 7 ;; Start.advance 1

theorem lowXorOk (sub : Bool) {d : Nat} (i c y : Nat) (x : Wire) (g z o : Bits) (r : Bank)
    (hx : (digitsOf x).length ≤ d) (hy : (valKey y).length ≤ d)
    (hn : K (i+1) ≤ d) :
    Good d (lowXor sub)
      (g::valKey (i)::valKey (c)::digitsOf x::z::o::valKey (y)::[]::[]::[]::r)
      ((pushGate (.logic xor2 (Start.high x) (⟨y,true,!sub⟩) (i)) g)::valKey (i+1)::valKey (c)::digitsOf x::z::o::valKey (y)::valKey (i)::[]::[]::r) := by
  let a := pushGate (.logic xor2 (Start.high x) (⟨y,true,!sub⟩) (i)) g
  have hi := Start.earlier hn
  have h0 := binaryOk (i:=3) (j:=6) (r:=valKey (i)::valKey (c)::digitsOf x::z::o::valKey (y)::[]::[]::[]::r)
    xor2 (Start.high x) (⟨y,true,!sub⟩) (i) (g)
    ⟨[valKey (i),valKey (c)],z::o::valKey (y)::[]::[]::[]::r,rfl,rfl⟩
    ⟨[valKey (i),valKey (c),digitsOf x,z,o],[]::[]::[]::r,rfl,rfl⟩
    ⟨[],valKey (c)::digitsOf x::z::o::valKey (y)::[]::[]::[]::r,rfl,rfl⟩
    (hx) (hy) (keyShort hi)
  have h1 := twinOk (i:=0) (j:=6) (F:=fun U V => U::valKey (c)::digitsOf x::z::o::valKey (y)::V::[]::[]::r)
    ⟨fun V => ⟨[],valKey (c)::digitsOf x::z::o::valKey (y)::V::[]::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[U,valKey (c),digitsOf x,z,o,valKey (y)],[]::[]::r,rfl,fun _ => rfl⟩⟩
    (valKey (i)) (a) (keyShort hi)
  have h2 := advanceOk (i:=i) (hn) [a] (valKey (c)::digitsOf x::z::o::valKey (y)::valKey (i)::[]::[]::r)
  exact h0.next (h1.next (h2))
#print axioms lowXorOk
end SatReview.Gen.Hist.VM.Trial

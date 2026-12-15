import TrialXor
namespace SatReview.Gen.Hist.VM.Trial
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start
def lowAnd (sub : Bool) := binaryOp and2 3 6 true (!sub) ;; Start.twin 1 8 ;; Start.advance 1

theorem lowAndOk (sub : Bool) {d : Nat} (i c y : Nat) (x : Wire) (g z o : Bits) (r : Bank)
    (hx : (digitsOf x).length ≤ d) (hy : (valKey y).length ≤ d)
    (hn : K (i+3) ≤ d) :
    Good d (lowAnd sub)
      (g::valKey (i+2)::valKey (c)::digitsOf x::z::o::valKey (y)::valKey (i)::[]::[]::r)
      ((pushGate (.logic and2 (Start.high x) (⟨y,true,!sub⟩) (i+2)) g)::valKey (i+3)::valKey (c)::digitsOf x::z::o::valKey (y)::valKey (i)::valKey (i+2)::[]::r) := by
  let a := pushGate (.logic and2 (Start.high x) (⟨y,true,!sub⟩) (i+2)) g
  have hi := Start.earlier hn
  have h0 := binaryOk (i:=3) (j:=6) (r:=valKey (i+2)::valKey (c)::digitsOf x::z::o::valKey (y)::valKey (i)::[]::[]::r)
    and2 (Start.high x) (⟨y,true,!sub⟩) (i+2) (g)
    ⟨[valKey (i+2),valKey (c)],z::o::valKey (y)::valKey (i)::[]::[]::r,rfl,rfl⟩
    ⟨[valKey (i+2),valKey (c),digitsOf x,z,o],valKey (i)::[]::[]::r,rfl,rfl⟩
    ⟨[],valKey (c)::digitsOf x::z::o::valKey (y)::valKey (i)::[]::[]::r,rfl,rfl⟩
    (hx) (hy) (keyShort hi)
  have h1 := twinOk (i:=0) (j:=7) (F:=fun U V => U::valKey (c)::digitsOf x::z::o::valKey (y)::valKey (i)::V::[]::r)
    ⟨fun V => ⟨[],valKey (c)::digitsOf x::z::o::valKey (y)::valKey (i)::V::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[U,valKey (c),digitsOf x,z,o,valKey (y),valKey (i)],[]::r,rfl,fun _ => rfl⟩⟩
    (valKey (i+2)) (a) (keyShort hi)
  have h2 := advanceOk (i:=i+2) (hn) [a] (valKey (c)::digitsOf x::z::o::valKey (y)::valKey (i)::valKey (i+2)::[]::r)
  exact h0.next (h1.next (h2))
#print axioms lowAndOk
end SatReview.Gen.Hist.VM.Trial

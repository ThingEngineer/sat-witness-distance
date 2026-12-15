import StartLowXor
namespace SatReview.Gen.Hist.VM.Start
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit
def sumXor := binaryOp xor2 7 2 true true ;; advance 1

theorem sumXorOk {d : Nat} (i c y : Nat) (x : Wire) (g z o : Bits) (r : Bank)
    (hc : (valKey c).length ≤ d)
    (hn : K (i+2) ≤ d) :
    Good d sumXor
      (g::valKey (i+1)::valKey (c)::digitsOf x::z::o::valKey (y)::valKey (i)::[]::[]::r)
      ((pushGate (.logic xor2 (plain i) (plain c) (i+1)) g)::valKey (i+2)::valKey (c)::digitsOf x::z::o::valKey (y)::valKey (i)::[]::[]::r) := by
  let a := pushGate (.logic xor2 (plain i) (plain c) (i+1)) g
  have hi := earlier hn
  have h0 := binaryOk (i:=7) (j:=2) (r:=valKey (i+1)::valKey (c)::digitsOf x::z::o::valKey (y)::valKey (i)::[]::[]::r)
    xor2 (plain i) (plain c) (i+1) (g)
    ⟨[valKey (i+1),valKey (c),digitsOf x,z,o,valKey (y)],[]::[]::r,rfl,rfl⟩
    ⟨[valKey (i+1)],digitsOf x::z::o::valKey (y)::valKey (i)::[]::[]::r,rfl,rfl⟩
    ⟨[],valKey (c)::digitsOf x::z::o::valKey (y)::valKey (i)::[]::[]::r,rfl,rfl⟩
    (keyShort (earlier hi)) (hc) (keyShort hi)
  have h1 := advanceOk (i:=i+1) (hn) [a] (valKey (c)::digitsOf x::z::o::valKey (y)::valKey (i)::[]::[]::r)
  exact h0.next (h1)
#print axioms sumXorOk
end SatReview.Gen.Hist.VM.Start

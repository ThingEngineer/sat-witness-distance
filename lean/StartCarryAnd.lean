import StartLowAnd
namespace SatReview.Gen.Hist.VM.Start
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit
def carryAnd := binaryOp and2 7 2 true true ;; twin 1 9 ;; advance 1

theorem carryAndOk {d : Nat} (i c y : Nat) (x : Wire) (g z o : Bits) (r : Bank)
    (hc : (valKey c).length ≤ d)
    (hn : K (i+4) ≤ d) :
    Good d carryAnd
      (g::valKey (i+3)::valKey (c)::digitsOf x::z::o::valKey (y)::valKey (i)::valKey (i+2)::[]::r)
      ((pushGate (.logic and2 (plain i) (plain c) (i+3)) g)::valKey (i+4)::valKey (c)::digitsOf x::z::o::valKey (y)::valKey (i)::valKey (i+2)::valKey (i+3)::r) := by
  let a := pushGate (.logic and2 (plain i) (plain c) (i+3)) g
  have hi := earlier hn
  have h0 := binaryOk (i:=7) (j:=2) (r:=valKey (i+3)::valKey (c)::digitsOf x::z::o::valKey (y)::valKey (i)::valKey (i+2)::[]::r)
    and2 (plain i) (plain c) (i+3) (g)
    ⟨[valKey (i+3),valKey (c),digitsOf x,z,o,valKey (y)],valKey (i+2)::[]::r,rfl,rfl⟩
    ⟨[valKey (i+3)],digitsOf x::z::o::valKey (y)::valKey (i)::valKey (i+2)::[]::r,rfl,rfl⟩
    ⟨[],valKey (c)::digitsOf x::z::o::valKey (y)::valKey (i)::valKey (i+2)::[]::r,rfl,rfl⟩
    (keyShort (earlier (earlier (earlier hi)))) (hc) (keyShort hi)
  have h1 := twinOk (i:=0) (j:=8) (F:=fun U V => U::valKey (c)::digitsOf x::z::o::valKey (y)::valKey (i)::valKey (i+2)::V::r)
    ⟨fun V => ⟨[],valKey (c)::digitsOf x::z::o::valKey (y)::valKey (i)::valKey (i+2)::V::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[U,valKey (c),digitsOf x,z,o,valKey (y),valKey (i),valKey (i+2)],r,rfl,fun _ => rfl⟩⟩
    (valKey (i+3)) (a) (keyShort hi)
  have h2 := advanceOk (i:=i+3) (hn) [a] (valKey (c)::digitsOf x::z::o::valKey (y)::valKey (i)::valKey (i+2)::valKey (i+3)::r)
  exact h0.next (h1.next (h2))
#print axioms carryAndOk
end SatReview.Gen.Hist.VM.Start

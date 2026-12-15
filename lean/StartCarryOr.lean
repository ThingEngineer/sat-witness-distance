import StartCarryAnd
namespace SatReview.Gen.Hist.VM.Start
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit
def carryOr := binaryOp or2 8 9 true true ;; wipe 2 ;; twin 1 2 ;; advance 1

theorem carryOrOk {d : Nat} (i c y : Nat) (x : Wire) (g z o : Bits) (r : Bank)
    (hc : (valKey c).length ≤ d)
    (hn : K (i+5) ≤ d) :
    Good d carryOr
      (g::valKey (i+4)::valKey (c)::digitsOf x::z::o::valKey (y)::valKey (i)::valKey (i+2)::valKey (i+3)::r)
      ((pushGate (.logic or2 (plain (i+2)) (plain (i+3)) (i+4)) g)::valKey (i+5)::valKey (i+4)::digitsOf x::z::o::valKey (y)::valKey (i)::valKey (i+2)::valKey (i+3)::r) := by
  let a := pushGate (.logic or2 (plain (i+2)) (plain (i+3)) (i+4)) g
  have hi := earlier hn
  have h0 := binaryOk (i:=8) (j:=9) (r:=valKey (i+4)::valKey (c)::digitsOf x::z::o::valKey (y)::valKey (i)::valKey (i+2)::valKey (i+3)::r)
    or2 (plain (i+2)) (plain (i+3)) (i+4) (g)
    ⟨[valKey (i+4),valKey (c),digitsOf x,z,o,valKey (y),valKey (i)],valKey (i+3)::r,rfl,rfl⟩
    ⟨[valKey (i+4),valKey (c),digitsOf x,z,o,valKey (y),valKey (i),valKey (i+2)],r,rfl,rfl⟩
    ⟨[],valKey (c)::digitsOf x::z::o::valKey (y)::valKey (i)::valKey (i+2)::valKey (i+3)::r,rfl,rfl⟩
    (keyShort (earlier (earlier hi))) (keyShort (earlier hi)) (keyShort hi)
  have h1 := clearAt [a,valKey (i+4)] (valKey (c)) (digitsOf x::z::o::valKey (y)::valKey (i)::valKey (i+2)::valKey (i+3)::r) (hc)
  have h2 := twinOk (i:=0) (j:=1) (F:=fun U V => U::V::digitsOf x::z::o::valKey (y)::valKey (i)::valKey (i+2)::valKey (i+3)::r)
    ⟨fun V => ⟨[],V::digitsOf x::z::o::valKey (y)::valKey (i)::valKey (i+2)::valKey (i+3)::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[U],digitsOf x::z::o::valKey (y)::valKey (i)::valKey (i+2)::valKey (i+3)::r,rfl,fun _ => rfl⟩⟩
    (valKey (i+4)) (a) (keyShort hi)
  have h3 := advanceOk (i:=i+4) (hn) [a] (valKey (i+4)::digitsOf x::z::o::valKey (y)::valKey (i)::valKey (i+2)::valKey (i+3)::r)
  exact h0.next (h1.next (h2.next (h3)))
#print axioms carryOrOk
end SatReview.Gen.Hist.VM.Start

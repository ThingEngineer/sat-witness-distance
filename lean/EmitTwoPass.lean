import EmitSpareSpan
namespace SatReview.Gen.Hist.VM.Emit
open Names Iso Aff Selector Schedule Query Forge
def readCost (n : Nat) := 1+(1+(22*n+1))
def outputCost (n : Nat) := readCost n + (5+(18*n+1+1))

theorem readPass (xs : Signals)
    (g : Bits) (r : Bank) :
    Runs receiveAll.code (arena (ready (outputBits xs g) [] [] r)) (readCost (spareWeight xs))
      (arena (prepare g (pending xs [false]) (odd xs) r)) := by
  let b := outputBits xs g
  have f := write 0 [b,[]] [] ([]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r) false
  have k := write 0 [b,[],[false],[],[]] [] ([]::[]::[]::[]::[]::[]::[]::[]::r) false
  have w := reading xs g [false] false r
  have e : parity xs false = odd xs := by unfold parity; cases odd xs <;> rfl
  rw [e] at w
  let u := pending xs [false]
  let p := odd xs
  exact f.sound.thenRun (k.sound.thenRun (Span.close [] g ([]::[p]::[]::[]::u::[]::[]::[]::[]::[]::[]::[]::[]::r) w))

theorem twoPass (xs : Signals)
    (g : Bits) (r : Bank) :
    Runs outputsCode.code (arena (ready (outputBits xs g) [] [] r)) (outputCost (spareWeight xs))
      (arena (ready g [false] (ownerBits (spares xs)) r)) := by
  let o := ownerBits (spares xs)
  have a := readPass xs g r
  have b := anchorOk 0 (odd xs) g (pending xs [false]) r
  have k := restoring xs g [false] (padding (odd xs)) r
  have u := Span.close [g,[],[],[],[]] [] ([]::[]::[]::[]::[]::o::[]::[]::r) k
  have v := write 0 [g,[],[],[]] [] ([]::[]::[]::[]::[]::[]::o::[]::[]::r) false
  exact a.thenRun (b.sound.thenRun (u.thenRun v.sound))


#print axioms readPass
#print axioms twoPass
end SatReview.Gen.Hist.VM.Emit

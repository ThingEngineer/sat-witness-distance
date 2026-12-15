import CompleteStore
namespace SatReview.Gen.Hist.VM.Complete
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def rev : Flow.Piece := ⟨Columns.reverseCode.code,Forge.price Columns.reverseCode⟩
theorem revOk (xs : Signals) (g : Bits) (r : Bank) :
    Executes rev (Columns.stack [] [] (pending xs [false]) g r)
      (Columns.stack [] [] [] (outputBits xs g) r) := by
  have p : (pending xs [false]).length ≤ Flow.mass (Columns.stack [] [] (pending xs [false]) g r) :=
    Flow.field (x:=Columns.stack [] [] (pending xs [false]) g r) (.tail _ (.tail _ (.head _)))
  rw [Panels.sameSize] at p
  have a := outputBounds xs []
  apply Flow.charge (p:=Columns.reverseCode)
  exact Columns.reverseOk xs [] [] g r (fun x hx => Nat.le_trans (a.right.right x hx) p)
    (Nat.le_trans a.left p)
def assemble := Flow.join Arrange (Flow.join rev Store)
theorem assembleOk (xs : Signals) (g i z w t n y : Bits) (r : Bank) :
    Executes assemble (ArrangeInput g i z w t n y (pending xs [false]) r)
      (Emit.start (outputBits xs g) r) :=
  Flow.link (ArrangeOk g i z w t n y (pending xs [false]) r)
    (Flow.link (revOk xs g ([]::[]::[]::[]::[]::[]::[]::[]::[]::r)) (StoreOk (outputBits xs g) r))
#print axioms revOk
#print axioms assembleOk
end SatReview.Gen.Hist.VM.Complete

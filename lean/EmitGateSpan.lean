import EmitWeights
namespace SatReview.Gen.Hist.VM.Emit
open Names Iso Aff Selector Schedule Query Forge
theorem unfoldSpan (xs : Gates) (g : Bits) (tail : Bus) (r : Bank) :
    Span 0 stepCode (2331 * weights xs)
      (suffixBank (tape xs g) [] tail r) (suffixBank g (expand xs) tail r) := by
  induction xs generalizing g with
  | nil => exact Span.idle _ _ _
  | cons a xs ih =>
    have h := (fieldsFit (args a) (gateBits a []) (Nat.le_refl _)).left
    let ts := expand xs
    have u := Forge.once [] (recordBits a g)
      ([]::[]::[]::Forge.signs ts::[]::[]::[]::[]::[]::[]::ownerBits (Gen.slots ts tail)::[]::[]::r)
      (stepOk a h g ts tail r)
    rw [weights,Nat.mul_add]
    exact (ih _).plus (priced u stepPrice)

theorem gateSpan (xs : Gates) (tail : Bus) (r : Bank) :
    Runs gateLoop.code (arena (ready (tape xs [false]) [false] (ownerBits tail) r))
      (2331 * weights xs + 1)
      (arena (ready [] (Forge.signs (expand xs)) (ownerBits (Gen.slots (expand xs) tail)) r)) := by
  let a := Forge.signs (expand xs)
  let e := ownerBits (Gen.slots (expand xs) tail)
  exact Span.close [] [] ([]::[]::[]::a::[]::[]::[]::[]::[]::[]::e::[]::[]::r)
    (unfoldSpan xs [false] tail r)
#print axioms unfoldSpan
#print axioms gateSpan
end SatReview.Gen.Hist.VM.Emit

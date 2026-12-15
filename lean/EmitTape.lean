import EmitFieldSize
namespace SatReview.Gen.Hist.VM.Emit
open Names Iso Aff Selector Schedule Query Forge
-- The head of the list is the first logical operation. The emitter
-- pops the last operation first, so prepending preserves the row order.
def tape : Gates → Bits → Bits
  | [],b => b
  | a::as,b => tape as (true::recordBits a b)

theorem tapeLower (xs : Gates) (b : Bits) : xs.length+b.length ≤ (tape xs b).length := by
  induction xs generalizing b with
  | nil => exact Nat.le_of_eq (Nat.zero_add _)
  | cons a xs ih =>
    have h := fieldsFit (args a) (gateBits a b) (Nat.le_refl _)
    have l : b.length ≤ (recordBits a b).length := Nat.le_trans (gateRange a b).left h.right
    rw [List.length_cons,Nat.succ_add]
    exact Nat.le_trans (Nat.add_le_add_left (Nat.succ_le_succ l) xs.length)
      (ih (true::recordBits a b))

theorem popGate {d : Nat} (a : Gate) (g : Bits)
    (h : (recordBits a g).length ≤ d) (ts : Rows) (tail : Bus) (r : Bank) :
    Forge.Walk d 0 stepCode 1 (suffixBank (true::recordBits a g) ts tail r)
      (suffixBank g (rows a++ts) tail r) := by
  have l := (fieldsFit (args a) (gateBits a g) h).left
  exact Forge.once [] (recordBits a g)
    ([]::[]::[]::Forge.signs ts::[]::[]::[]::[]::[]::[]::ownerBits (Gen.slots ts tail)::[]::[]::r)
    (stepOk a l g ts tail r)

theorem allGates {d : Nat} (xs : Gates) (g : Bits) (h : (tape xs g).length ≤ d)
    (tail : Bus) (r : Bank) :
    Forge.Walk d 0 stepCode xs.length (suffixBank (tape xs g) [] tail r)
      (suffixBank g (expand xs) tail r) := by
  induction xs generalizing g with
  | nil => exact Forge.Walk.nil _ _ _ _
  | cons a xs ih =>
    have l := Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (tapeLower xs (true::recordBits a g)) h)
    exact (ih _ h).append (popGate a g (Nat.le_trans (Nat.le_succ _) l) _ tail r)
#print axioms tapeLower
#print axioms popGate
#print axioms allGates
end SatReview.Gen.Hist.VM.Emit

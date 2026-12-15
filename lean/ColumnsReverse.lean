import ColumnsTurn
namespace SatReview.Gen.Hist.VM.Columns
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def stack (g i s v : Bits) (r : Bank) := g::i::s::[]::v::r
theorem turn {d : Nat} (xs : Signals) (g i u s : Bits) (r : Bank) (p : Small xs d) :
    Forge.Walk d 2 Turn xs.length (stack g i (pending xs s) (false::u) r)
      (stack g i s (outputBits xs u) r) := by
  induction xs generalizing s with
  | nil => exact Forge.Walk.nil _ _ _ _
  | cons x xs ih =>
    have t := ih (token (outKey x) s) (fun z hz => p z (.tail _ hz))
    exact t.append (once [g,i] (packetWord (outKey x) s) ([]::outputBits xs u::r)
      (TurnOk g i (outKey x) s (outputBits xs u) r (p x (.head _))))
def reverseCode := put 4 false ;; each 2 Turn
theorem reverseOk {d : Nat} (xs : Signals) (g i u : Bits) (r : Bank)
    (p : Small xs d) (l : xs.length ≤ d) :
    Good d reverseCode (stack g i (pending xs [false]) u r)
      (stack g i [] (outputBits xs u) r) :=
  (write d [g,i,pending xs [false],[]] u r false).next
    (Forge.Walk.exit [g,i] [] ([]::outputBits xs u::r) (turn xs g i u [false] r p) l)
#print axioms turn
#print axioms reverseOk
end SatReview.Gen.Hist.VM.Columns

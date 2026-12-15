import CascadeRead
namespace SatReview.Gen.Hist.VM.Cascade
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def up := Flow.join pop (Flow.join Tensor.machine (Flow.join Shift (Flow.join Complete.rev Copy)))
def top (xs : Signals) (i : Nat) (g h s : Bits) (r : Bank) :=
  deck g (Signal.digit i) (outputBits xs []) h s r
def stack (xs : Signals) (s : Bits) := packetWord (outputBits xs []) s
theorem upOk (xs ys : Signals) (i : Nat) (g h s : Bits) (r : Bank)
    (a : Tile.signed xs) (b : Tile.signed ys) (p : i ≤ g.length) :
    let v := Tensor.patch xs ys i
    Executes Cascade.up (top ys i g h (stack xs s) r)
      (top v.value v.next (Tensor.written xs ys i g) h s r) := by
  let z := Tensor.written xs ys i g
  let v := Tensor.patch xs ys i
  let k := Signal.digit v.next
  let t := h::s::r
  let u := []::[]::[]::[]::[]::[]::[]::t
  have l := popOk g (Signal.digit i) (outputBits xs []) (outputBits ys []) h s r
  have m := Tensor.generated xs ys g [false] t a b p
  have w := ShiftOk z k (pending v.value [false]) u
  have j := reverseOk z k v.value u
  have e := CopyOk z k (outputBits v.value []) ([]::[]::[]::[]::[]::t)
  exact Flow.link l (Flow.link m (Flow.link w (Flow.link j e)))
#print axioms upOk
end SatReview.Gen.Hist.VM.Cascade

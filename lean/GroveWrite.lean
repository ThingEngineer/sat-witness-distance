import GroveKey
namespace SatReview.Gen.Hist.VM.Grove
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial
def header (a : Gate) := polar (args a) (gateBits a [])
def writer (i j k l : Nat) (bits : Bits) :=
  literal bits ;; spill l 0 ;; spill k 0 ;; spill j 0 ;; spill i 0 ;; put 0 true

theorem headerLaw (a : Gate) (g : Bits) :
    header a ++ g = polar (args a) (gateBits a g) := by cases a <;> rfl

theorem writerOk {d i j k l : Nat} {r : Bank} (a : Gate) (g : Bits)
    (h : Emit.Fits (args a) d)
    (u : Start.Cell r i (digitsOf (args a).a)) (v : Start.Cell r j (digitsOf (args a).b))
    (w : Start.Cell r k (digitsOf (args a).c)) (z : Start.Cell r l (digitsOf (args a).z)) :
    Good d (writer i j k l (header a)) (g::r) (pushGate a g::r) := by
  have t := literalOk d (header a) g r
  rw [headerLaw] at t
  let s := polar (args a) (gateBits a g)
  let x := packetWord (digitsOf (args a).z) s
  let y := packetWord (digitsOf (args a).c) x
  let b := packetWord (digitsOf (args a).b) y
  exact t.next ((saveCell z s h.z).next ((saveCell w x h.c).next
    ((saveCell v y h.b).next ((saveCell u b h.a).next (write d [] _ r true)))))
#print axioms headerLaw
#print axioms writerOk
end SatReview.Gen.Hist.VM.Grove

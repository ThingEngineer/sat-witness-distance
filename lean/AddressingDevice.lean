import AddressingOrder
namespace SatReview.Gen.Hist.VM.Addressing
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def code := Addressing.count ;; Addressing.turn
def device : Piece := ⟨Addressing.code.code,Forge.price Addressing.code⟩
def initial (g i : Bits) (xs : Signals) (k c : Nat) (r : Bank) :=
  Columns.stack g i [] (outputBits xs []) ([]::[]::Roster.ticks k::Roster.ticks c::r)
theorem generated (g i : Bits) (xs : Signals) (k c : Nat) (r : Bank)
    (h : xs.length = (k+k)*c) :
    Executes device (Addressing.input g i (Signal.data xs) k c r)
      (initial g i xs.reverse k c r) := by
  let z := Addressing.input g i (Signal.data xs) k c r
  have a : (Signal.data xs).length ≤ Flow.mass z := Flow.field (x:=z) (.tail _ (.tail _ (.head _)))
  have l : (Roster.ticks k).length ≤ Flow.mass z := by
    apply Flow.field (x:=z)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have q : (Roster.ticks c).length ≤ Flow.mass z := by
    apply Flow.field (x:=z)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have p := countOk g i (Signal.data xs) r l q
  rw [← h] at p
  exact Flow.charge (p:=Addressing.code)
    (p.next (turnOk xs g i ([]::Roster.ticks k::Roster.ticks c::r) a))
#print axioms generated
end SatReview.Gen.Hist.VM.Addressing

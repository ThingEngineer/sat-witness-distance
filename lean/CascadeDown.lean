import CascadeStep
namespace SatReview.Gen.Hist.VM.Cascade
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def down := Flow.join Duplex.axis Push
def center := Flow.join Duplex.axis Base
def trail (b : Gen.Block) (xs : Signals) (r : Bank) :=
  outputBits xs []::Duplex.ticks b::Duplex.enc b::Duplex.dim b::[]::r
def edge (b : Gen.Block) (xs : Signals) (i : Nat) (g : Bits) :=
  tape (Duplex.gates b xs i) g
variable (b : Gen.Block) (xs : Signals) (i c : Nat) (g h s : Bits) (r : Bank)
theorem downOk (w : Columns.rectangular b) (a : Tile.signed xs)
    (l : b.width ≤ xs.length) (p : i ≤ g.length) :
    let v := Duplex.side b xs i
    Executes Cascade.down (Duplex.entry b xs i c g h s [] r)
      (Duplex.entry b (xs.drop b.width) v.next c (edge b xs i g)
        (true::h) (stack v.value s) [] r) :=
  Flow.link (Duplex.axisOk b xs i c g h s r w a l p)
    (PushOk _ _ _ _ _ _ _ _ _ _ r)
theorem centerOk (w : Columns.rectangular b) (a : Tile.signed xs)
    (l : b.width ≤ xs.length) (p : i ≤ g.length) :
    let v := Duplex.side b xs i
    Executes center (Duplex.entry b xs i 0 g h s [] r)
      (top v.value v.next (edge b xs i g) h s (trail b (xs.drop b.width) r)) :=
  Flow.link (Duplex.axisOk b xs i 0 g h s r w a l p)
    (BaseOk _ _ _ _ _ _ _ _ _ _ r)
#print axioms downOk
#print axioms centerOk
end SatReview.Gen.Hist.VM.Cascade

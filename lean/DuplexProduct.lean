import DuplexPair
namespace SatReview.Gen.Hist.VM.Duplex
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def product (b : Gen.Block) (xs : Signals) (i : Nat) :=
  patch (side b xs i).value (Duplex.right b xs i).value (Duplex.right b xs i).next
def records (b : Gen.Block) (xs : Signals) (i : Nat) :=
  two b xs i ++ Tile.grid (side b xs i).value (Duplex.right b xs i).value (Duplex.right b xs i).next
def result (b : Gen.Block) (xs : Signals) (i c : Nat) (g y u : Bits) (r : Bank) :=
  let t := product b xs i
  Duplex.entry b (rest b xs) t.next c (tape (records b xs i) g) y (pending t.value u) [] ([]::r)
def post := Flow.join Move (Flow.join Tile.machine Return)
theorem pairFresh (b : Gen.Block) (xs : Signals) (i : Nat) (g : Bits) (p : i ≤ g.length) :
    (Duplex.right b xs i).next ≤ (tape (two b xs i) g).length := by
  rw [two,tapeJoin]
  exact sideFresh b _ _ _ (sideFresh b xs i g p)
theorem fresh (b : Gen.Block) (xs : Signals) (i : Nat) (g : Bits) (p : i ≤ g.length) :
    (product b xs i).next ≤ (tape (records b xs i) g).length := by
  rw [records,tapeJoin]
  exact Tile.fresh _ _ (pairFresh b xs i g p)
theorem productOk (b : Gen.Block) (xs : Signals) (i c : Nat) (g y u : Bits) (r : Bank)
    (p : i ≤ g.length) :
    Executes post (Duplex.output b xs i c g y u r) (result b xs i c g y u r) := by
  let w := tape (two b xs i) g
  let a := side b xs i
  let j := Duplex.right b xs i
  let k := Duplex.ticks b
  let v := Roster.ticks c
  let x := outputBits (rest b xs) []
  let t := enc b
  let n := Duplex.dim b
  let z := v::t::n::y::[]::x::k::[]::[]::[]::[]::[]::r
  have m := MoveOk w (Signal.digit j.next) x k v t n y u
    (outputBits j.value []) (outputBits a.value []) r
  have q := Tile.generated a.value j.value w u z (sideSigned b xs i)
    (sideSigned b _ _) (pairFresh b xs i g p)
  have f := ReturnOk (Tile.written a.value j.value j.next w) (Signal.digit (product b xs i).next)
    (pending (product b xs i).value u) v t n y x k r
  dsimp only [result,records]
  rw [tapeJoin]
  exact Flow.link m (Flow.link q f)
def machine := Flow.join both post
theorem generated (b : Gen.Block) (xs : Signals) (i c : Nat) (g y u : Bits) (r : Bank)
    (h : Columns.rectangular b) (a : Tile.signed xs)
    (l : b.width+b.width ≤ xs.length) (p : i ≤ g.length) :
    Executes machine (Duplex.entry b xs i c g y u [] ([]::r)) (result b xs i c g y u r) :=
  Flow.link (pairOk b xs i c g y u r h a l p) (productOk b xs i c g y u r p)
#print axioms pairFresh
#print axioms fresh
#print axioms productOk
#print axioms generated
end SatReview.Gen.Hist.VM.Duplex

import DuplexSpec
namespace SatReview.Gen.Hist.VM.Duplex
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def prep := Flow.join Save Send
def unload := Flow.join Collect Reset
def axis := Flow.join Addressing.takeOne (Flow.join prep (Flow.join Columns.machine unload))
theorem load (b : Gen.Block) (xs : Signals) (i c : Nat) (g y u : Bits) (r : Bank)
    (l : b.width ≤ xs.length) :
    Executes prep (Addressing.divided g (Signal.digit i) xs b.width c (Duplex.tail b y u [] r))
      (Columns.source (xs.take b.width) b i g (stash b xs c y u r)) := by
  let j := Signal.digit i
  let x := outputBits (xs.take b.width) []
  let z := outputBits (xs.drop b.width) []
  let k := Duplex.ticks b
  let v := Roster.ticks c
  let t := enc b
  let n := Duplex.dim b
  have p := SaveOk g j x z k v t n y u r
  have q := SendOk g j x t n y u z k v r
  rw [Columns.source,Columns.tail,(len _ _ l).left]
  exact Flow.link p q
theorem release (b : Gen.Block) (xs : Signals) (i c : Nat) (g y u : Bits) (r : Bank) :
    Executes unload (Columns.axisResult (xs.take b.width) b i g (stash b xs c y u r))
      (afterOne b xs i c g y u r) := by
  let a := side b xs i
  let w := tape (gates b xs i) g
  let j := Signal.digit a.next
  let o := outputBits a.value []
  let x := outputBits (xs.take b.width) []
  let z := outputBits (xs.drop b.width) []
  let k := Duplex.ticks b
  let v := Roster.ticks c
  let t := enc b
  let n := Duplex.dim b
  exact Flow.link (CollectOk w j o x y u z k v t n r) (ResetOk w j z y u k v t n o r)
theorem axisOk (b : Gen.Block) (xs : Signals) (i c : Nat) (g y u : Bits) (r : Bank)
    (h : Columns.rectangular b) (a : Tile.signed xs) (l : b.width ≤ xs.length) (p : i ≤ g.length) :
    Executes Duplex.axis (Duplex.entry b xs i c g y u [] r) (afterOne b xs i c g y u r) := by
  have t := Columns.full (xs.take b.width) b i g (stash b xs c y u r) (signs xs _ a).left p h
  rw [← Columns.sameAxis _ _ _ _ _ (len _ _ l).left.symm] at t
  exact Flow.link (Addressing.groupOk _ _ _ _ _ _ l)
    (Flow.link (Duplex.load b xs i c g y u r l) (Flow.link t (release b xs i c g y u r)))
#print axioms load
#print axioms release
#print axioms axisOk
end SatReview.Gen.Hist.VM.Duplex

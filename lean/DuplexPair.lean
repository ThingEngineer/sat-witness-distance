import DuplexReturn
namespace SatReview.Gen.Hist.VM.Duplex
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def both := Flow.join Duplex.axis (Flow.join Store Duplex.axis)
def right (b : Gen.Block) (xs : Signals) (i : Nat) :=
  side b (xs.drop b.width) (side b xs i).next
def two (b : Gen.Block) (xs : Signals) (i : Nat) :=
  gates b xs i ++ gates b (xs.drop b.width) (side b xs i).next
def rest (b : Gen.Block) (xs : Signals) := (xs.drop b.width).drop b.width
def output (b : Gen.Block) (xs : Signals) (i c : Nat) (g y u : Bits) (r : Bank) :=
  let t := Duplex.right b xs i
  Duplex.entry b (rest b xs) t.next c (tape (two b xs i) g) y u (outputBits t.value [])
    (outputBits (side b xs i).value []::r)
theorem sideFresh (b : Gen.Block) (xs : Signals) (i : Nat) (g : Bits) (p : i ≤ g.length) :
    (side b xs i).next ≤ (tape (gates b xs i) g).length :=
  Cross.keepKeys (axisM _ _) (axisLog _ _) p
theorem sideSigned (b : Gen.Block) (xs : Signals) (i : Nat) :
    Tile.signed (side b xs i).value :=
  Columns.positive (Columns.first b) i
theorem cancel {a b c : Nat} (h : a+c ≤ b+c) : a ≤ b := by
  induction c with
  | zero => exact h
  | succ _ ih => exact ih (Nat.le_of_succ_le_succ h)
theorem pairOk (b : Gen.Block) (xs : Signals) (i c : Nat) (g y u : Bits) (r : Bank)
    (h : Columns.rectangular b) (a : Tile.signed xs)
    (l : b.width+b.width ≤ xs.length) (p : i ≤ g.length) :
    Executes both (Duplex.entry b xs i c g y u [] ([]::r)) (Duplex.output b xs i c g y u r) := by
  let j := side b xs i
  let z := xs.drop b.width
  let w := tape (gates b xs i) g
  have m := Nat.le_trans (Nat.le_add_right _ _) l
  have e := (len xs b.width m).right
  have b2 : b.width ≤ z.length := Duplex.cancel (Nat.le_trans l (Nat.le_of_eq e.symm))
  have s := StoreOk w (Signal.digit j.next) (outputBits z []) (Duplex.ticks b) (Roster.ticks c)
    (enc b) (Duplex.dim b) y u (outputBits j.value []) r
  have v := axisOk b z j.next c w y u (outputBits j.value []::r) h (signs xs _ a).right
    b2 (sideFresh b xs i g p)
  dsimp only [Duplex.output,two]
  rw [tapeJoin]
  exact Flow.link (axisOk b xs i c g y u ([]::r) h a m p) (Flow.link s v)
#print axioms sideFresh
#print axioms sideSigned
#print axioms cancel
#print axioms pairOk
end SatReview.Gen.Hist.VM.Duplex

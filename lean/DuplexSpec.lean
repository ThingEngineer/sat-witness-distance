import DuplexReset
namespace SatReview.Gen.Hist.VM.Duplex
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def enc (b : Gen.Block) := Matrix.stream b.width b.rows.enum
def dim (b : Gen.Block) := Roster.ticks (Columns.first b).length
def ticks (b : Gen.Block) := Roster.ticks b.width
def tail (b : Gen.Block) (y u o : Bits) (r : Bank) :=
  enc b::Duplex.dim b::y::u::[]::[]::[]::[]::[]::o::r
def entry (b : Gen.Block) (xs : Signals) (i c : Nat) (g y u o : Bits) (r : Bank) :=
  Addressing.initial g (Signal.digit i) xs b.width c (Duplex.tail b y u o r)
def side (b : Gen.Block) (xs : Signals) (i : Nat) := axisRun (xs.take b.width) [b] i
def gates (b : Gen.Block) (xs : Signals) (i : Nat) := (axisLog (xs.take b.width) [b] i).gates
def afterOne (b : Gen.Block) (xs : Signals) (i c : Nat) (g y u : Bits) (r : Bank) :=
  let a := side b xs i
  Duplex.entry b (xs.drop b.width) a.next c (tape (gates b xs i) g) y u (outputBits a.value []) r
def stash (b : Gen.Block) (xs : Signals) (c : Nat) (y u : Bits) (r : Bank) :=
  y::u::outputBits (xs.drop b.width) []::Duplex.ticks b::Roster.ticks c::enc b::Duplex.dim b::[]::r
theorem len (xs : Signals) (k : Nat) (l : k ≤ xs.length) :
    (xs.take k).length = k ∧ (xs.drop k).length+k = xs.length := by
  induction k generalizing xs with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    cases xs with
    | nil => cases l
    | cons _ xs =>
      have t := ih xs (Nat.le_of_succ_le_succ l)
      exact ⟨congrArg Nat.succ t.left,congrArg Nat.succ t.right⟩
theorem signs (xs : Signals) (k : Nat) (a : Tile.signed xs) :
    Tile.signed (xs.take k) ∧ Tile.signed (xs.drop k) := by
  induction k generalizing xs with
  | zero => exact ⟨fun _ h => (by cases h),a⟩
  | succ k ih =>
    cases xs with
    | nil => exact ⟨a,a⟩
    | cons x xs =>
      have t := ih xs (fun y hy => a y (.tail _ hy))
      refine ⟨?_,t.right⟩
      intro y hy
      have e : y ∈ x::xs.take k := hy
      cases e with
      | head => exact a x (.head _)
      | tail _ v => exact t.left _ v
#print axioms len
#print axioms signs
end SatReview.Gen.Hist.VM.Duplex

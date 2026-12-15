import MatchRowJoined
namespace SatReview.Gen.Hist.VM.Matrix
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def block (xs ys : Signals) (p : Nat × Bits) := MatchRow.row xs ys p.fst p.snd
def logB (xs ys : Signals) (p : Nat × Bits) : Logged (block xs ys p) :=
  MatchRow.rowLog _ _ _ _
abbrev RowsB := List (Nat × Bits)
def allRows (xs ys : Signals) (rs : RowsB) := forA rs (block xs ys)
def logs (xs ys : Signals) (rs : RowsB) : Logged (allRows xs ys rs) :=
  forLog (logB xs ys)
def finish (xs ys : Signals) (rs : RowsB) (i : Nat) (g : Bits) :=
  tape (logs xs ys rs i).gates g
def part (xs ys : Signals) (p : Nat × Bits) (i : Nat) := block xs ys p i
theorem step (xs ys : Signals) (p : Nat × Bits) (rs : RowsB) (i : Nat) (g : Bits) :
    finish xs ys (p::rs) i g =
      finish xs ys rs (part xs ys p i).next (MatchRow.written xs ys p.fst p.snd i g) := by
  have h : (logs xs ys (p::rs) i).gates =
      ((logB xs ys p i).gates ++ (logs xs ys rs (part xs ys p i).next).gates) ++ [] := rfl
  rw [finish,h,Tile.emptyRight,tapeJoin]
  rfl
def cellBits (m : Nat) (p : Nat × Bits) (s : Bits) :=
  packetWord (Direct.word m p.fst) (packetWord p.snd s)
def stream (m : Nat) : RowsB → Bits
  | [] => [false]
  | p::rs => true::cellBits m p (stream m rs)
def valid (ys : Signals) (rs : RowsB) := ∀ p, p ∈ rs → p.snd.length = ys.length
#print axioms step
end SatReview.Gen.Hist.VM.Matrix

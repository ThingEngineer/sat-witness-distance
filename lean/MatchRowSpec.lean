import MatchRowRelease
namespace SatReview.Gen.Hist.VM.MatchRow
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def row (xs ys : Signals) (j : Nat) (w : Bits) :=
  seqB (indicator (signsFor xs j)) fun a => writeRow ys a w
def rowLog (xs ys : Signals) (j : Nat) (w : Bits) : Logged (row xs ys j w) :=
  seqLog (indicatorLog _) (fun _ => writeLog _ _ _)
def written (xs ys : Signals) (j : Nat) (w : Bits) (i : Nat) (g : Bits) :=
  tape (MatchRow.rowLog xs ys j w i).gates g
def source (xs ys : Signals) (j i : Nat) (w g : Bits) (r : Bank) :=
  MatchRow.input xs j i g (w::outputBits ys []::r)
def result (xs ys : Signals) (j i : Nat) (w g : Bits) (r : Bank) :=
  written xs ys j w i g::Signal.digit (row xs ys j w i).next::[]::[]::[]::[]::[]::[]::
    outputBits ys []::r
theorem fresh (xs ys : Signals) (j i : Nat) (w g : Bits) (p : i ≤ g.length) :
    (row xs ys j w i).next ≤ (written xs ys j w i g).length :=
  Cross.keepKeys (seqM (indicatorM _) (fun _ => writeM _ _ _)) (MatchRow.rowLog _ _ _ _) p
#print axioms fresh
end SatReview.Gen.Hist.VM.MatchRow

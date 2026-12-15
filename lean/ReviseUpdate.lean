import ReviseWrap
namespace SatReview.Gen.Hist.VM.Revise
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def maps (v : HistoryState) := putList putMap v.fst []
def after (v : HistoryState) (w : Nat) (xs : List Nat) : HistoryState :=
  (⟨v.snd/2^w,xs⟩::v.fst,Revise.next w v.snd xs.length)
def meta (v : HistoryState) (w : Nat) (r : Bank) :=
  Forge.binary v.snd::Roster.ticks w::r
def input (v : HistoryState) (w : Nat) (xs : List Nat) (r : Bank) :=
  Sift.result xs (Revise.maps v) (Sift.pad (meta v w r))
def output (v : HistoryState) (r : Bank) :=
  []::[]::[]::[]::[]::[]::[]::historyBits v::Sift.pad r
def machine := Flow.join Align (Flow.join Revise.compute Wrap)
theorem updateOk (v : HistoryState) (w : Nat) (xs : List Nat) (r : Bank) (h : 2^w ≤ v.snd) :
    Executes machine (Revise.input v w xs r) (Revise.output (after v w xs) r) := by
  let z := putList putNumber xs (Revise.maps v)
  let c := Roster.ticks xs.length
  let q := Forge.binary (v.snd/2^w)
  let n := Forge.binary (Revise.next w v.snd xs.length)
  exact Flow.link (AlignOk c z (Forge.binary v.snd) (Roster.ticks w) r)
    (Flow.link (computeOk w v.snd xs.length h (z::Sift.pad r))
      (WrapOk q n (tally xs.length) z (Sift.pad r)))
#print axioms updateOk
end SatReview.Gen.Hist.VM.Revise

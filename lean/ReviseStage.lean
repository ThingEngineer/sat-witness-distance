import ReviseOpen
namespace SatReview.Gen.Hist.VM.Revise
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def stage (a b : Nat) := Flow.join Revise.unpack (Flow.join (Sift.joined a b) machine)
theorem runStage {s : SurveyVotes.Tape} {a b : Nat} {f : Nat → Bool}
    (h : SurveyVotes.Correct s a b f) (v : HistoryState) (r : Bank) (l : 2^s.width ≤ v.snd) :
    Executes (stage a b) (entry s v r)
      (Revise.output (after v s.width (Sift.selected f (2^s.width))) r) :=
  Flow.link (readHistory s v r) (Flow.link (Sift.combine h (Revise.maps v) (meta v s.width r))
    (updateOk v s.width _ r l))
def source (q : Chance) (m : Program) (base : Input) (v : HistoryState) (bits : Bits) :=
  let d := atStage base v
  SurveyVotes.source d (voteRecords q (stageCap q base) m d bits) (sampleSize q (stageCap q base))
theorem stageOk (q : Chance) (m : Program) (base : Input) (v : HistoryState) (bits : Bits)
    (e : stageBits q (stageCap q base) m (atStage base v) ≤ bits.length)
    (o : LayoutOK (atStage base v)) (b : Gen.Block) (k : Nat)
    (ax : base.axes = Panels.pairs b k) (h : b.rows.length = 2^b.width)
    (l : base.r = (b.width+b.width)*k+1) (r : Bank) (u : threshold base ≤ v.snd) :
    Executes (stage (markMean q+1) (markScale q)) (entry (Revise.source q m base v bits) v r)
      (Revise.output (chooseNext q m base v bits) r) := by
  rw [chooseNext,if_pos u]
  exact runStage (SurveyVotes.correct q (stageCap q base) m (atStage base v) bits e o b k ax h l)
    v r (Nat.le_trans (Nat.le_add_right _ _) u)
#print axioms runStage
#print axioms stageOk
end SatReview.Gen.Hist.VM.Revise

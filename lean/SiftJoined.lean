import SiftFront
namespace SatReview.Gen.Hist.VM.Sift
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def entry (s : SurveyVotes.Tape) (t : Bits) (r : Bank) := SurveyVotes.input s ([]::t::r)
def pad (r : Bank) := []::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r
def joined (a b : Nat) := Flow.join Save (Flow.join (SurveyVotes.machine a b)
  (Flow.join Front Sift.machine))
theorem combine {s : SurveyVotes.Tape} {a b : Nat} {f : Nat → Bool}
    (h : SurveyVotes.Correct s a b f) (t : Bits) (r : Bank) :
    Executes (joined a b) (entry s t r) (result (Sift.selected f (2^s.width)) t (pad r)) := by
  let k := Roster.ticks (2^s.width)
  let v := serialize (2^s.width) f
  have u := SaveOk (ones s.width) s.margin s.records s.count s.gates s.owners k t r
  have g := FrontOk (SurveyVotes.index s.width 0) s.margin s.records s.count s.gates s.owners v k t r
  exact Flow.link u (Flow.link (SurveyVotes.generate h (k::t::r))
    (Flow.link g (Sift.execute f _ (Nat.lt_of_le_of_lt (Nat.zero_le _) (Walsh.expLarge _)) t (pad r))))
theorem kept (q : Chance) (A : Nat) (m : Program) (d : Input) (bits : Bits)
    (e : stageBits q A m d ≤ bits.length) (o : LayoutOK d) (b : Gen.Block) (k : Nat)
    (ax : d.axes = Panels.pairs b k) (h : b.rows.length = 2^b.width)
    (l : d.r = (b.width+b.width)*k+1) (t : Bits) (r : Bank) :
    Executes (joined (markMean q+1) (markScale q))
      (entry (SurveyVotes.source d (voteRecords q A m d bits) (sampleSize q A)) t r)
      (result (voted q A m d bits).fst.kept t (pad r)) :=
  combine (SurveyVotes.correct q A m d bits e o b k ax h l) t r
#print axioms combine
#print axioms kept
end SatReview.Gen.Hist.VM.Sift

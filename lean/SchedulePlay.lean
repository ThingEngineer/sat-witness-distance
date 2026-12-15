import ScheduleRecord
namespace SatReview.Gen.Hist.VM.Schedule
open Names Iso Aff Selector
theorem playEq (t n : Nat) (f : HistoryState → Bits → HistoryState)
    (b : Bits) (x : HistoryState) :
    play f (chunks t n b) x = finishState t f n x b := by
  induction n generalizing b x with
  | zero => rfl
  | succ _ ih => exact ih _ _

theorem inactive (q : Chance) (m : Program) (base : Input) (x : HistoryState)
    (h : x.snd < threshold base) (xs : Bank) : play (chooseNext q m base) xs x = x := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have e : chooseNext q m base x a = x := if_neg (Nat.not_le_of_gt h)
    rw [play,e,ih]

theorem idleSuffix (q : Chance) (m : Program) (base : Input) (x : HistoryState)
    (h : x.snd < threshold base) (t n : Nat) (a z : Bits) (e : a.length = n*t) :
    finishState t (chooseNext q m base) n x (a++z) = x ∧
    flatten (chunks t n (a++z)) = a ∧ (a++z).drop (n*t) = z := by
  rw [← playEq]
  exact ⟨inactive q m base x h _,(partition _ _ _ _ e).right⟩

def replay (q : Chance) (m : Program) (base : Input) (xs : Bank) :=
  play (chooseNext q m base) xs (startStage base)

def sequence (p : Params) (y b : Bits) := chunks (allot p y) (rounds p y) b

theorem replayExact {n : Nat} (g : CNF (n+1)) (q : Chance) (m : Program) (b : Bits) :
    let base := instanceAt q g
    replay q m base (sequence (params q m) (putCNF g []) b) =
      lastVote q (stageAllowance q m (votingScale q base)) m base b := by
  dsimp only
  rw [replay,sequence,allotExact,roundsExact,playEq]
  rfl
#print axioms playEq
#print axioms inactive
#print axioms idleSuffix
#print axioms replayExact
end SatReview.Gen.Hist.VM.Schedule

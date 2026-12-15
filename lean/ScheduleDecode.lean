import ScheduleTrace
namespace SatReview.Gen.Hist.VM.Schedule
open Names Iso Aff Selector
-- Recover the chronological blocks from the saved ledger.
def unpackLog : Nat → Bits → Bank → Bank × Bits
  | 0,u,r => (r,u)
  | n+1,u,r =>
    let v := unframe u []
    unpackLog n v.snd (v.fst::r)

theorem logInverse (xs : Bank) (u : Bits) (r : Bank) :
    unpackLog xs.length (play logStep xs u) r = (xs++r,u) := by
  induction xs generalizing u with
  | nil => rfl
  | cons a xs ih =>
    have move (n : Nat) (b : Bits) :
        unpackLog (n+1) b r =
        let v := unpackLog n b r
        let l := unframe v.snd []
        (l.fst::v.fst,l.snd) := by
      clear ih
      generalize r = q
      induction n generalizing b q with
      | zero => rfl
      | succ _ h => exact h _ _
    rw [List.length_cons,play,move,ih]
    dsimp only
    rw [logStep,unframeLaw,undo]
    rfl

def transcript (t n : Nat) (b : Bits) := play logStep (chunks t n b) []

theorem decodeTrace (t n : Nat) (b : Bits) :
    unpackLog n (transcript t n b) [] = (chunks t n b,[]) := by
  have v := logInverse (chunks t n b) [] []
  rw [chunkCount] at v
  have e (l : Bank) : l++[] = l := by
    induction l with
    | nil => rfl
    | cons x l ih => exact congrArg (List.cons x) ih
  rw [e] at v
  exact v
#print axioms logInverse
#print axioms decodeTrace
end SatReview.Gen.Hist.VM.Schedule

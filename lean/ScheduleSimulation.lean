import ScheduleOnline
namespace SatReview.Gen.Hist.VM.Schedule
open Names Iso Aff Selector
-- Local simulation suffices. The relation may depend on the formula
-- and the number of stages remaining.
def encodeAnswer {n : Nat} : Option (Word n) → Option Bits
  | none => none
  | some w => some (serialize n (extend n w))

theorem resultEq {n : Nat} (v : Option (Word n)) (z : Bits) :
    result (encodeAnswer v) z = asReply z v := by cases v <;> rfl

def Models (C : Client) (q : Chance) (m : Program) :=
  ∀ n (g : CNF (n+1)), Width g → fitsAddress q g →
    let y := putCNF g []
    let d := instanceAt q g
    let t := stageAllowance q m (votingScale q d)
    ∃ R : Nat → Bank → HistoryState → Prop,
      R (stageCap q d) (seed C) (startStage d) ∧
      (∀ i u v a, R (i+1) u v → List.length a = t →
        R i (C.update y u a) (chooseNext q m d v a)) ∧
      ∀ u v, R 0 u v → C.output y u = encodeAnswer (extract (atStage d v) g)

theorem simulate {t : Nat} {R : Nat → Bank → HistoryState → Prop}
    {f : Bank → Bits → Bank} {g : HistoryState → Bits → HistoryState}
    (step : ∀ i u v a, R (i+1) u v → List.length a = t → R i (f u a) (g v a))
    (n : Nat) (u : Bank) (v : HistoryState) (a : Bits) (s : R n u v) (l : a.length = n*t) :
    R 0 (play f (chunks t n a) u) (finishState t g n v a) := by
  induction n generalizing u v a with
  | zero => exact s
  | succ n ih =>
    rw [Nat.succ_mul,Nat.add_comm] at l
    have h := splitBits a t (n*t) l
    exact ih _ _ _ (step n u v _ s h.left) h.right

theorem clientAnswers {C : Client} {q : Chance} {m : Program} (a : Models C q m) :
    VotingAnswers q m (answer C (params q m)) := by
  intro x j _ n g w _ v b l z
  cases a n g w v with
  | intro R r =>
    have t := simulate r.right.left _ _ _ b r.left l
    have e := r.right.right _ _ t
    have f := exactSplit g q m b z l
    unfold answer state
    rw [f.left,f.right.right,sequence,allotExact,roundsExact,e,resultEq]
    rfl
#print axioms resultEq
#print axioms simulate
#print axioms clientAnswers
end SatReview.Gen.Hist.VM.Schedule

import SegmentLaw
namespace SatReview.Gen.Hist.VM
open Names
open Iso

def recoveryCode (C : Listing) := sliceBlock ++ C.map (relocate 20)
def recoveryBudget (d : Clock) := sliceBudget.add (clockBudget d)

def CoreRuns (c : Clock) (C : Listing) (k : Nat) (d : Clock) (A : RecoveryFn) :=
  (∀ x j a, shrinkingTape (A x j a)) ∧
  ∀ x j a b, j ≤ leading x → a.length ≤ lengthFor x j → b.length ≤ c.bound x.length →
    Route C (sliced 0 x a b j (zeros k)) (d.bound x.length)
      (trialReturn C (k+1) j x (A x j a b))

theorem recoveryExit (C : Listing) (k j : Nat) (x : Bits) (v : Reply) :
    moved 20 (trialReturn C (k+1) j x v) = trialReturn (recoveryCode C) (k+1) j x v := by
  rw [recoveryCode]
  have l : (sliceBlock ++ C.map (relocate 20)).length = 20+C.length := by
    rw [lenCat,mapLen]
    rfl
  cases v <;> unfold trialReturn <;> dsimp only <;> rw [l] <;> rfl

theorem splitRuns {c d : Clock} {C : Listing} {k : Nat} {A : RecoveryFn} (h : CoreRuns c C k d A) :
    TrialRuns c (recoveryCode C) (k+1) (recoveryBudget d).clock (splitTrial A) := by
  constructor
  · intro x j b z e
    exact Nat.le_trans (h.left x j _ _ z e) (dropAtMost b _)
  · intro x j b l e
    have g := placed (recoveryCode C)
    unfold recoveryCode at g
    have v := placedParts g
    have r : Includes (recoveryCode C) 0 sliceBlock := v.left
    have t := shiftRoute r (sliceRun x b j l (zeros k))
    have a := h.right x j (b.take (lengthFor x j)) (b.drop (lengthFor x j)) l (takeAtMost b _) (Nat.le_trans (dropAtMost b _) e)
    have u := shiftRoute (P:=recoveryCode C) (p:=20) v.right a
    rw [recoveryExit] at u
    exact (t.join u).weaken ((recoveryBudget d).covers _)

def RecoveryImplementation (q : Chance) (m : Program) :=
  ∃ C k d A, CoreRuns (tapeClock q m) C k d A ∧ Recovers q m A

theorem trialOfCore {q : Chance} {m : Program} (h : RecoveryImplementation q m) :
    SingleTrial q m := by
  cases h with
  | intro C v =>
    cases v with
    | intro k u =>
      cases u with
      | intro d z =>
        cases z with
        | intro A y => exact ⟨_,_,_,_,splitRuns y.left,splitStream y.right⟩

theorem isolationRuntime {q : Chance} (h : Randomized (uniqueOn restricted3) q)
    (impl : ∀ m, uniqueCorrect m q → RecoveryImplementation q m) : InRP satLanguage :=
  trialRuntime h (fun m a => trialOfCore (impl m a))
#print axioms recoveryExit
#print axioms splitRuns
#print axioms trialOfCore
#print axioms isolationRuntime
end SatReview.Gen.Hist.VM

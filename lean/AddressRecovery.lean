import DirectScan
namespace SatReview.Gen.Hist.Walsh
open Names
variable {e : Nat}

def recoveryCoins (q : Chance) (m : Program) (g : CNF (e+1)) (d L : Nat) :=
  if addressBits d L ≤ e+1 then coinBudget q m (instanceFor g d L) else 0

def recover (q : Chance) (m : Program) (g : CNF (e+1)) (d L : Nat) : Bits → Option (Word (e+1)) :=
  if addressBits d L ≤ e+1 then votedWitness q m (instanceFor g d L) g else fun _ => direct g

theorem addressRecovery {q : Chance} (h : Randomized (uniqueOn restricted3) q) :
    ∃ m, uniqueCorrect m q ∧ ∀ e (g : CNF (e+1)) d L,
      (∀ b v, recover q m g d L b = some v → Sat g v) ∧
      (¬ addressBits d L ≤ e+1 →
        2^(e+1) ≤ periodCap d L ∧ recoveryCoins q m g d L = 0 ∧
        (Has g → ∀ b, ∃ v, recover q m g d L b = some v)) ∧
      (Width g → 0 < d → 0 < L → markScale q*(72*2)*8 ≤ L →
        (addressBits d L ≤ e+1 → errorFits q g d L) →
        Unique g → AtLeast 15 16 (recoveryCoins q m g d L)
          (fun b => ∃ v, recover q m g d L b = some v)) := by
  cases explicitRecovery h with
  | intro m hm =>
    refine ⟨m,hm.left,?_⟩
    intro n f d L
    have a := hm.right n f d L
    unfold recover recoveryCoins
    cases Nat.lt_or_ge (n+1) (addressBits d L) with
    | inl short =>
      have no := Nat.not_le_of_gt short
      rw [if_neg no,if_neg no]
      refine ⟨fun _ v => directSound f v,
        fun _ => ⟨(directBound no).right,rfl,fun s _ => directComplete f s⟩,?_⟩
      intro _ _ _ _ _ u
      cases u with
      | intro w hw => exact directSuccess f ⟨w,hw.left⟩
    | inr fit =>
      rw [if_pos fit,if_pos fit]
      exact ⟨a.left,fun no => False.elim (no fit),
        fun wf dp lp large err => (a.right wf dp lp large fit (err fit)).right⟩
#print axioms addressRecovery
end SatReview.Gen.Hist.Walsh

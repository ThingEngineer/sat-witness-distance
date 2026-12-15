import DeterministicOracle
namespace SatReview.Gen.Hist.VM
open Names
open Iso
def travel (m : Program) (send : Input → Bits) : List Input → Nat
  | [] => 0
  | u::us => oracleTime m.clock (send u).length + travel m send us

def totalFee (fee : Input → Nat) : List Input → Nat
  | [] => 0
  | u::us => fee u + totalFee fee us

theorem travelBound (m : Program) (send : Input → Bits) (fee : Input → Nat)
    (p : ∀ u, (send u).length+1 ≤ fee u) (D : Nat) (xs : List Input) (l : totalFee fee xs ≤ D) :
    travel m send xs ≤ totalFee fee xs * (oracleBudget m.clock).clock.bound D := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    rw [totalFee] at l
    have h := Nat.le_trans (p x) (Nat.le_trans (Nat.le_add_right _ _) l)
    have u := Nat.le_trans ((oracleBudget m.clock).covers _)
      (monotoneClock _ (Nat.le_of_succ_le h))
    have e : 1 ≤ fee x := Nat.le_trans (Nat.zero_lt_succ _) (p x)
    have v := Nat.mul_le_mul_right ((oracleBudget m.clock).clock.bound D) e
    rw [Nat.one_mul] at v
    rw [travel,totalFee,Rank.addProduct]
    exact Nat.add_le_add (Nat.le_trans u v) (ih (Nat.le_trans (Nat.le_add_left _ _) l))

def traceBudget (m : Program) (c : Clock) :=
  (clockBudget c).mul (applyBudget (oracleBudget m.clock).clock (clockBudget c))

theorem boundTrace (m : Program) (send : Input → Bits) (fee : Input → Nat)
    (p : ∀ u, (send u).length+1 ≤ fee u) (c : Clock) (s : Nat) (xs : List Input)
    (l : totalFee fee xs ≤ c.bound s) :
    travel m send xs ≤ (traceBudget m c).clock.bound s :=
  Nat.le_trans (travelBound m send fee p _ xs l)
    (Nat.le_trans (Nat.mul_le_mul_right _ l) ((traceBudget m c).covers _))

theorem fees (m : Program) (xs : List Input) :
    totalFee (oracleCharge m) xs = charge m xs ∧
    totalFee (restrictedOracleCharge m) xs = restrictedCharge m xs := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    exact ⟨congrArg (Nat.add (oracleCharge m x)) ih.left,
      congrArg (Nat.add (restrictedOracleCharge m x)) ih.right⟩
#print axioms travelBound
#print axioms boundTrace
#print axioms fees
end SatReview.Gen.Hist.VM

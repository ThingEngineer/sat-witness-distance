import BatchLedger
namespace SatReview.Gen.Hist.VM
open Names
open Iso
variable {n : Nat}
-- A slot can be unused. A used slot charges every call in every listed stage.
def Billed (q : Chance) (m : Program) (g : CNF n) (j cost : Nat) :=
  cost = 0 ∨ ∃ (e : Nat) (f : CNF (e+1)) (u : Nat) (x : Nat → HistoryState),
    e+1 = vars n j ∧ f.length = clauses n g.length j ∧
    u ≤ stageCap q (voteBase q f) ∧ (∀ i, i < u → shrinking q (voteBase q f) (x i)) ∧
    cost = sumFirst (fun i => batchBill q m (voteBase q f) (x i)) u

theorem slotBound {q : Chance} {m : Program} {g : CNF n} {j cost : Nat}
    (l : j ≤ n+1) (a : Billed q m g j cost) :
    let D := scaleLimit q (putCNF g []).length
    cost ≤ batchCap q m D * D := by
  cases a with
  | inl h => rw [h]; exact Nat.zero_le _
  | inr h =>
    cases h with
    | intro e v =>
      cases v with
      | intro f v =>
        cases v with
        | intro u v =>
          cases v with
          | intro x z =>
            rw [z.right.right.right.right]
            exact singleLedger m (baseLimit q g f j l z.left z.right.left) u
              z.right.right.left x z.right.right.right.left

theorem batchAccount (q : Chance) (m : Program) (g : CNF n) (bill : Nat → Nat → Nat)
    (h : ∀ r, r < 16 → ∀ j, j < n+1 → Billed q m g (j+1) (bill r j)) :
    sumFirst (fun r => sumFirst (bill r) (n+1)) 16 ≤
      (allBatches q m).clock.bound (putCNF g []).length := by
  apply Nat.le_trans _ ((allBatches q m).covers _)
  apply sumCeiling
  intro r hr
  have u := sumCeiling (bill r) (a:=n+1) (fun j e => slotBound e (h r hr j e))
  exact Nat.le_trans u (Nat.mul_le_mul_left _ (Nat.succ_le_succ (declaredBound g [])))
#print axioms slotBound
#print axioms batchAccount
end SatReview.Gen.Hist.VM

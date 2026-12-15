import IsolationClock
namespace SatReview.Gen.Hist.Iso
open Names
variable {n : Nat}
def padded (a : Attempt n) (t : Nat) : Attempt n :=
  ⟨t,fun b => a.run (b.take a.cost)⟩

theorem paddedSafe {g : CNF n} {a : Attempt n} (h : safe g a) (t : Nat) :
    safe g (padded a t) := fun b v => h (b.take a.cost) v

theorem paddedRate {a : Attempt n} {t : Nat} (l : a.cost ≤ t)
    (h : tapes a.cost < 2*wins a.cost a.run) :
    tapes (padded a t).cost < 2*wins (padded a t).cost (padded a t).run := by
  have p : 0 < tapes (t-a.cost) := by rw [tapeCard]; exact powPos _
  have u := Nat.mul_lt_mul_of_pos_right h p
  rw [← tapeMul,widthSplit l,Rank.reassoc] at u
  have e : wins (padded a t).cost (padded a t).run = wins a.cost a.run * tapes (t-a.cost) :=
    coinPadding l (fun b => found (a.run b))
  rw [e]
  exact u

def decision (a : Attempt n) (b : Bits) := (a.run b).isSome = true

theorem decisionLaw (a : Attempt n) (h : tapes a.cost < 2*wins a.cost a.run) :
    AtLeast 1 2 a.cost (decision a) := by
  refine ⟨wins a.cost a.run,tallyBits (fun b => (a.run b).isSome) a.cost,?_⟩
  rw [Nat.one_mul]
  exact Nat.le_of_lt h

theorem decisionSafe {g : CNF n} {a : Attempt n} (h : safe g a) (b : Bits)
    (e : decision a b) : Has g := by
  cases (foundIff (a.run b)).mp e with
  | intro v u => exact ⟨v,h b v u⟩
#print axioms paddedSafe
#print axioms paddedRate
#print axioms decisionLaw
#print axioms decisionSafe
end SatReview.Gen.Hist.Iso

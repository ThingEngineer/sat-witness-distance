import GoodAttempt
namespace SatReview.Gen.Hist.Iso
open Names
variable {n : Nat} {g : CNF n} {a c : Attempt n}
def retry (a c : Attempt n) : Attempt n :=
  ⟨a.cost+c.cost,fun b =>
    match a.run (b.take a.cost) with
    | none => c.run (b.drop a.cost)
    | some v => some v⟩

theorem retrySafe (u : safe g a) (v : safe g c) : safe g (retry a c) := by
  intro b w h
  unfold retry at h
  dsimp only at h
  cases e : a.run (b.take a.cost) with
  | none => rw [e] at h; exact v _ _ h
  | some x => rw [e] at h; cases h; exact u _ _ e

theorem failedBoth (a c : Attempt n) (b : Bits) :
    bit (!( (retry a c).run b).isSome) =
      bit (!(a.run (b.take a.cost)).isSome) * bit (!(c.run (b.drop a.cost)).isSome) := by
  unfold retry
  dsimp only
  cases a.run (b.take a.cost) <;> cases c.run (b.drop a.cost) <;> rfl

theorem retryProduct (a c : Attempt n) : misses (retry a c) = misses a * misses c := by
  unfold misses failures
  rw [coinEq _ _ _ (fun b _ => failedBoth a c b)]
  exact splitProduct a.cost c.cost (fun b => bit (!(a.run b).isSome))
    (fun b => bit (!(c.run b).isSome))

theorem retryTapes (a c : Attempt n) : tapes (retry a c).cost = tapes a.cost*tapes c.cost :=
  tapeMul _ _

def lowRisk (a : Attempt n) := 128*misses a ≤ 113*tapes a.cost

theorem leftSafeRate (h : lowRisk a) (c : Attempt n) : lowRisk (retry a c) := by
  rw [lowRisk,retryProduct,retryTapes,← Rank.reassoc,← Rank.reassoc 113]
  exact Nat.mul_le_mul h (missBound c)

theorem rightSafeRate (a : Attempt n) (h : lowRisk c) : lowRisk (retry a c) := by
  rw [lowRisk,retryProduct,retryTapes,rotateProduct 128,rotateProduct 113]
  exact Nat.mul_le_mul (missBound a) h

def blank (n : Nat) : Attempt n := ⟨0,fun _ => none⟩

theorem blankSafe (g : CNF n) : safe g (blank n) := by
  intro _ _ h
  cases h
#print axioms retrySafe
#print axioms failedBoth
#print axioms retryProduct
#print axioms retryTapes
#print axioms leftSafeRate
#print axioms rightSafeRate
#print axioms blankSafe
end SatReview.Gen.Hist.Iso

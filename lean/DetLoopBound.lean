import SteadyTrace
namespace SatReview.Gen.Hist.VM.DetLoop
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
open SatReview.Gen.Hist.VM.Steady
variable {α : Exponent} {n : Nat} (P : Fitted.Plan α) (m : Program) (g : CNF n)
def count := Hist.cap (Fitted.fuel P g) (Fitted.base P g)
theorem shrinks (w : Width g) {v : HistoryState} (h : Fitted.reached P g (classAnswer m) v) :
    v.snd ≤ 2^(Fitted.base P g).n := by
  have a := reachableDescent (Fitted.legal P g w) rfl (Fitted.pos P g)
    (Fitted.pace P g (classAnswer m)) h
  exact (sumDrop (Nat.lt_of_lt_of_le (Fitted.pos P g) (Nat.le_add_right _ _)) a).left
variable {D : Nat}
theorem storedAt (w : Width g) (x : (Fitted.base P g).n ≤ D) (p : 2^(Fitted.base P g).r ≤ D)
    (i : Nat) : Query.stored D (snapshot P m g i) := by
  induction i with
  | zero =>
    intro b e
    have z : b ∈ ([] : List MapData) := e
    cases z
  | succ i ih =>
    rw [successor,Steady.tick]
    cases Steady.flag P g (snapshot P m g i) with
    | false => exact ih
    | true =>
      rw [if_pos rfl]
      intro b e
      rw [← Retain.exactNext] at e
      cases e with
      | tail _ t => exact ih _ t
      | head =>
        have l := Nat.le_trans (shrinks P m g w (reachedAt P m g i))
          (Nat.pow_le_pow_of_le_right (by decide : 0 < 2) x)
        exact storeBound (Nat.le_trans (quotientSmall (snapshot P m g i).snd (Fitted.base P g).r) l)
          p (Prune.decision P m g (snapshot P m g i))
#print axioms shrinks
#print axioms storedAt
end SatReview.Gen.Hist.VM.DetLoop

import IsolationSweep
namespace SatReview.Gen.Hist.Iso
open Names
variable {n : Nat} {q : Chance} {m : Program} {g : CNF n}
def search (q : Chance) (m : Program) (g : CNF n) :=
  repeatRun (series q m g (n+1)) 16

theorem searchSafe (q : Chance) (m : Program) (g : CNF n) : safe g (search q m g) :=
  repeatSafe (seriesSafe _ _ _ _) _

theorem searchFailure (ok : trusted q m) (w : Width g) (h : Has g) :
    128^16 * misses (search q m g) ≤ 113^16 * tapes (search q m g).cost :=
  repeatRisk (sweepRisk ok w h) 16

theorem strictFactor : 2*113^16 < 128^16 := by decide

theorem halfSuccess {r : Attempt n}
    (h : 128^16 * misses r ≤ 113^16 * tapes r.cost) :
    tapes r.cost < 2*wins r.cost r.run := by
  have p : 0 < tapes r.cost := by rw [tapeCard]; exact powPos _
  have a := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 h)
    (show 2*(113^16*tapes r.cost) < 128^16*tapes r.cost from by
      rw [← Rank.reassoc]; exact Nat.mul_lt_mul_of_pos_right strictFactor p)
  rw [rotateProduct 2] at a
  have u : 2*misses r < tapes r.cost := by
    cases Nat.lt_or_ge (2*misses r) (tapes r.cost) with
    | inl e => exact e
    | inr e => exact False.elim (Nat.not_le_of_gt a (Nat.mul_le_mul_left _ e))
  rw [← outcome,twiceN,Nat.add_comm (wins r.cost r.run)] at u
  have b : misses r < wins r.cost r.run := Rank.cancelLt u
  rw [← outcome,twiceN]
  exact Nat.add_lt_add_left b _

theorem asChance (r : Attempt n) (h : tapes r.cost < 2*wins r.cost r.run) :
    AtLeast 1 2 r.cost (fun b => ∃ v, r.run b = some v) := by
  refine ⟨wins r.cost r.run,winsTally r.cost r.run,?_⟩
  rw [Nat.one_mul]
  exact Nat.le_of_lt h

theorem searchSuccess (ok : trusted q m) (w : Width g) (h : Has g) :
    AtLeast 1 2 (search q m g).cost (fun b => ∃ v, (search q m g).run b = some v) :=
  asChance (search q m g) (halfSuccess (r:=search q m g) (searchFailure ok w h))
#print axioms searchSafe
#print axioms searchFailure
#print axioms strictFactor
#print axioms halfSuccess
#print axioms asChance
#print axioms searchSuccess
end SatReview.Gen.Hist.Iso

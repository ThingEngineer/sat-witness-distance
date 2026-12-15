import DriverClock
namespace SatReview.Gen.Hist.VM
open Names
open Iso

def denominator := 128^16
def numerator := denominator - 113^16

theorem usefulFraction : 113^16 + numerator = denominator := by decide
theorem overHalf : denominator ≤ 2*numerator := by decide

theorem highRate {n : Nat} {r : Attempt n} (h : denominator * Iso.misses r ≤ 113^16 * tapes r.cost) :
    numerator * tapes r.cost ≤ denominator * wins r.cost r.run := by
  have a := Nat.add_le_add_left h (denominator * wins r.cost r.run)
  rw [← Nat.mul_add,Iso.outcome] at a
  have e := congrArg (fun k => k*tapes r.cost) usefulFraction
  dsimp only at e
  rw [Rank.addProduct] at e
  rw [← e,Nat.add_comm (denominator * wins r.cost r.run)] at a
  exact plusCancel a

theorem paddingFraction {n : Nat} {r : Attempt n} {t : Nat} (l : r.cost ≤ t)
    (h : numerator * tapes r.cost ≤ denominator * wins r.cost r.run) :
    numerator * tapes t ≤ denominator * wins t (Iso.padded r t).run := by
  have u := Nat.mul_le_mul_right (tapes (t-r.cost)) h
  rw [Rank.reassoc,Rank.reassoc,← tapeMul,widthSplit l] at u
  have e : wins t (Iso.padded r t).run = wins r.cost r.run * tapes (t-r.cost) :=
    coinPadding l (fun b => found (r.run b))
  rw [e]
  exact u

theorem halfRate {t a : Nat} (h : numerator * tapes t ≤ denominator * a) :
    1 * tapes t ≤ 2*a := by
  have m := Nat.le_trans (Nat.mul_le_mul_right (tapes t) overHalf) (by
    rw [Rank.reassoc 2]
    exact Nat.mul_le_mul_left 2 h)
  rw [rotateProduct 2] at m
  rw [Nat.one_mul]
  exact Nat.le_of_mul_le_mul_left m (by decide : 0 < denominator)

theorem liftHit {n t : Nat} (r : Bits → Option (Word n)) (f : Event)
    (h : ∀ b : Bits, b.length = t → ∀ z, r b = some z → f b = true) :
    wins t r ≤ countYes t f := by
  apply coinMono
  intro b e
  dsimp only
  cases u : r b with
  | none => exact Nat.zero_le _
  | some z => rw [h b e z u]; exact Nat.le_refl _
#print axioms usefulFraction
#print axioms overHalf
#print axioms highRate
#print axioms paddingFraction
#print axioms halfRate
#print axioms liftHit
end SatReview.Gen.Hist.VM

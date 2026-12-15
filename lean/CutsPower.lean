import CutsReal
namespace SatReview.Gen.Hist.VM.Cuts
open Names Iso Aff
-- Comparison to a nonnegative rational power via the positive root.
def rootBound (n : Nat) (y r : Ratio) :=
  y.num^r.den ≤ y.den^r.den * n^r.num

-- For integer bases at least one, use the infimum of rational upper powers.
-- At base zero every upper exponent of a positive cut is positive.
def powerBound (n : Nat) (y : Ratio) (x : Positive) :=
  ∀ r : Ratio, ¬x.lower r → rootBound n y r
def excess (n d : Nat) : Ratio := ⟨d+d-n,2,by decide⟩
def radius (x : Positive) (n d : Nat) := Half n d ∨ powerBound n (excess n d) x

theorem rootMono {r s : Ratio} (a : 0 < r.num) (e : le r s)
    {n : Nat} {y : Ratio} (h : rootBound n y r) : rootBound n y s := by
  unfold rootBound at h
  unfold rootBound
  apply powReflect r.pos
  have l := Nat.pow_le_pow_of_le_left h s.den
  rw [powerTimes,powerRepeat,powerRepeat,powerRepeat] at l
  rw [powerTimes,powerRepeat,powerRepeat,powerRepeat,Nat.mul_comm s.den]
  apply Nat.le_trans l
  apply Nat.mul_le_mul_left
  cases n with
  | zero =>
    have z : 0 < r.num*s.den := Nat.mul_pos a s.pos
    cases j : r.num*s.den with
    | zero => rw [j] at z; cases z
    | succ k => rw [Nat.pow_succ,Nat.mul_zero]; exact Nat.zero_le _
  | succ n => exact Nat.pow_le_pow_of_le_right (Nat.succ_pos _) e

theorem powerRational (n : Nat) (y r : Ratio) (a : 0 < r.num) :
    powerBound n y (rational r a) ↔ rootBound n y r := by
  constructor
  · intro h
    exact h r (Nat.lt_irrefl _)
  · intro h s b
    cases Nat.lt_or_ge (s.num*r.den) (r.num*s.den) with
    | inl e => exact False.elim (b e)
    | inr e => exact rootMono a e h
#print axioms rootMono
#print axioms powerRational
end SatReview.Gen.Hist.VM.Cuts

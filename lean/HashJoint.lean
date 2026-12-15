import HashCounts
namespace SatReview.Gen.Hist.Iso
open Names
def joint (n j : Nat) (f : Nat → Nat) (x y : Nat) (b : Bits) :=
  live n j f x b * live n j f y b

def bounded (n : Nat) (f : Nat → Nat) := ∀ x, x < 2^n → f x ≤ 1

theorem liveSmall {n : Nat} {f : Nat → Nat} (a : bounded n f) (j : Nat) {x : Nat}
    (p : x < 2^n) (b : Bits) : live n j f x b ≤ 1 := by
  have u (v : Bool) : bit v ≤ 1 := by cases v <;> decide
  exact Nat.mul_le_mul (a x p) (u _)

theorem jointBound {n : Nat} {f : Nat → Nat} (a : bounded n f) (j : Nat) {x y : Nat}
    (p : x < 2^n) (q : y < 2^n) :
    square (2^j) * coinTotal (hashBits n j) (joint n j f x y) ≤
      (f x * (2^j * hit y x) + f x*f y) * tapes (hashBits n j) := by
  cases decEq x y with
  | isTrue e =>
    cases e
    have u := coinMono (hashBits n j) (joint n j f x x) (live n j f x) (by
      intro b _
      have l := Nat.mul_le_mul_left (live n j f x b) (liveSmall a j p b)
      rw [Nat.mul_one] at l
      exact l)
    apply Nat.le_trans (Nat.mul_le_mul_left _ u)
    rw [square,Rank.reassoc,liveMean,yesHit,Nat.mul_one,rotateProduct,← Rank.reassoc]
    exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  | isFalse e =>
    have s := secondHash j (separated p q e)
    have u (b : Bits) : joint n j f x y b =
        f x*f y * passBoth n j (asBit x) (asBit y) b := mulPair _ _ _ _
    rw [coinEq _ _ _ (fun b _ => u b),coinScale,rotateProduct,s,noHit _ _ e,
      Nat.mul_zero,Nat.mul_zero,Nat.zero_add]
    exact Nat.le_refl _

theorem rowBound {n : Nat} {f : Nat → Nat} (a : bounded n f) (j : Nat) {x : Nat} (p : x < 2^n) :
    square (2^j) * sumFirst (fun y => coinTotal (hashBits n j) (joint n j f x y)) (2^n) ≤
      f x * (2^j + sumFirst f (2^n)) * tapes (hashBits n j) := by
  rw [← scaleSum]
  apply Nat.le_trans (termwise _ _ _ (fun y h => jointBound a j p h))
  rw [sumRight,addSums,scaleSum,scaleSum,scaleSum,hitSum,if_pos p,Nat.mul_one,Nat.mul_add]
  exact Nat.le_refl _
#print axioms liveSmall
#print axioms jointBound
#print axioms rowBound
end SatReview.Gen.Hist.Iso

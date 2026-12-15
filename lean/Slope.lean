import PowerGap
namespace SatReview.Gen.Hist
open Names
def surcharge (k x S : Nat) := 4*k*(square x*S^(k-1))
def billPower (k x S : Nat) := S^k + surcharge k x S

theorem slopeLarge (r b R k : Nat) :
    let X := square (r+b)+R
    let Y := square (delta r b)+R
    r*X^k ≤ r*Y^k + b*surcharge k (r+b) X := by
  intro X Y
  have e : X = Y + 4*(r*b) := by
    have u := congrArg (fun a => a+R) (squareGap r b)
    exact u.trans (Nat.add_right_comm _ _ _)
  cases k with
  | zero => exact Nat.le_add_right _ _
  | succ k =>
    have u := Nat.mul_le_mul_left r (powerGap e k)
    rw [Nat.mul_add] at u
    refine Nat.le_trans u (Nat.add_le_add_left ?_ _)
    have h : r*((k+1)*(4*(r*b)*X^k)) = b*(4*(k+1)*(square r*X^k)) := by
      rw [rotateProduct r (k+1),Rank.reassoc 4 (r*b),rotateProduct r 4,
        Rank.reassoc r b,rotateProduct r b,rotateProduct r b,← Rank.reassoc r r,
        rotateProduct (k+1) 4,rotateProduct (k+1) b,rotateProduct 4 b]
      unfold square
      rw [Rank.reassoc 4 (k+1)]
    rw [h]
    exact Nat.mul_le_mul_left b (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_right _ (squareLe (Nat.le_add_right r b))))

theorem oneSlope (r a b R k : Nat) :
    let x := delta (a+r+b) a
    let y := delta (a+r) (a+b)
    let X := square x+R
    let Y := square y+R
    (a+r+b)*X^k + (a+b)*Y^k ≤
      a*X^k+(a+r)*Y^k + b*(billPower k x X + billPower k y Y) := by
  have ex : delta (a+r+b) a = r+b := (gapEq (Nat.add_assoc a r b).symm).right
  have ey : delta (a+r) (a+b) = delta r b := by rw [Nat.add_comm a r,Nat.add_comm a b,deltaShift]
  intro x y X Y
  have h : r*X^k ≤ r*Y^k + b*surcharge k x X := by
    have u := slopeLarge r b R k
    dsimp only at u
    rw [← ex,← ey] at u
    exact u
  have t := Nat.add_le_add_left h (a*X^k+a*Y^k)
  rw [← Nat.add_assoc (a*X^k+a*Y^k) (r*Y^k),Nat.add_assoc (a*X^k) (a*Y^k) (r*Y^k),
    ← Rank.addProduct a r (Y^k),Nat.add_right_comm (a*X^k) (a*Y^k)] at t
  rw [Rank.addProduct (a+r) b,Rank.addProduct a b,Rank.addProduct a r (X^k),swapPair]
  have q := Nat.add_le_add_right t (b*X^k+b*Y^k)
  rw [Nat.add_assoc _ (b*surcharge k x X),← Nat.mul_add,← Nat.mul_add,Nat.add_comm (surcharge k x X)] at q
  rw [← Nat.mul_add b]
  refine Nat.le_trans q (Nat.add_le_add_left (Nat.mul_le_mul_left _ ?_) _)
  unfold billPower
  rw [swapPair]
  exact Nat.add_le_add_left (Nat.le_add_right _ _) _

theorem pairedSlope (a c b R k : Nat) :
    let x := delta (a+b) c
    let y := delta a (c+b)
    let X := square x+R
    let Y := square y+R
    (a+b)*X^k + (c+b)*Y^k ≤ c*X^k + a*Y^k +
      b*(billPower k x X + billPower k y Y) := by
  cases deltaSplit a c with
  | inr e =>
    have u := oneSlope (delta a c) c b R k
    dsimp only at u
    rw [e] at u
    exact u
  | inl e =>
    have u := oneSlope (delta a c) a b R k
    dsimp only at u
    rw [e,deltaSwap (c+b) a,deltaSwap c (a+b),Nat.add_comm ((c+b)*_),
      Nat.add_comm (a*_),Nat.add_comm (billPower _ _ _)] at u
    exact u

#print axioms slopeLarge
#print axioms oneSlope
#print axioms pairedSlope
end SatReview.Gen.Hist

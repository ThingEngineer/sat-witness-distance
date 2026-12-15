import ClockBlocks
namespace SatReview.Gen.Hist.VM
open Names
def counterTime (c : Clock) (n : Nat) := c.factor + mulTime n (c.bound n)*c.power

theorem mulTimeMono (n : Nat) {d u : Nat} (l : d ≤ u) : mulTime n d ≤ mulTime n u :=
  Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ l) _)
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ l)) _)

theorem powersRun {P : Listing} (k p : Nat) (l : Placed P p (powersCode k p))
    (x : Bits) (d : Nat) (r : Bank) :
    let u := d*(x.length+1)^k
    Route P (counting p x d r) (mulTime x.length u*k) (counting (p+11*k) x u r) := by
  induction k generalizing p d with
  | zero =>
    dsimp only
    rw [Nat.pow_zero,Nat.mul_one]
    exact Route.stay _
  | succ k ih =>
    rw [powersCode] at l
    have a := placedParts l
    have b := mulRun (P:=P) (p:=p) a.left x d r
    have z := ih (p+11) a.right (d*(x.length+1))
    dsimp only at z ⊢
    have e : d*(x.length+1)^(k+1) = d*(x.length+1)*(x.length+1)^k := by
      rw [Nat.pow_succ,Nat.mul_comm ((x.length+1)^k),Rank.reassoc]
    have m := Nat.mul_le_mul_left d (Nat.pow_le_pow_of_le_right (Nat.zero_lt_succ x.length)
      (Nat.zero_le (k+1)))
    rw [Nat.pow_zero,Nat.mul_one] at m
    rw [Nat.add_right_comm p 11] at z
    rw [Nat.mul_succ 11,← Nat.add_assoc p,Nat.mul_succ (mulTime _ _),Nat.add_comm (_*k) (mulTime _ _)]
    have b' := b.weaken (mulTimeMono _ m)
    rw [e] at b' ⊢
    exact b'.join z

theorem counterRun {P : Listing} (c : Clock) (l : Placed P 0 (counter c)) (x : Bits) (r : Bank) :
    Route P (counting 0 x 0 r) (counterTime c x.length)
      (counting (counter c).length x (c.bound x.length) r) := by
  unfold counter at l
  have a := (placedParts l).right
  rw [constLen,Nat.zero_add] at a
  have b := constRun _ _ (placedParts l).left x 0 r
  rw [Nat.zero_add] at b
  rw [counter,lenCat,constLen,powerLen]
  exact b.join (powersRun c.power c.factor a x c.factor r)
#print axioms mulTimeMono
#print axioms powersRun
#print axioms counterRun
end SatReview.Gen.Hist.VM

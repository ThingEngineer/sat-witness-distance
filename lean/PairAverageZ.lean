import LinearMoment
namespace SatReview.Gen.Hist.Walsh
open Names
theorem gridTotal (f : Nat → Z) (m n : Nat) :
    total f (m*n) = total (fun i => total (fun j => f (i*n+j)) n) m := by
  induction m with
  | zero => rw [Nat.zero_mul]; rfl
  | succ m ih =>
    have u (x y : Nat) :
        total f (x+y) = total f x + total (fun i => f (x+i)) y := by
      induction y with
      | zero => exact (az _).symm
      | succ y h => rw [Nat.add_succ,total,h,total,aa]
    rw [Nat.succ_mul,u,ih,total]

theorem quotientTotal (f : Nat → Nat → Z) (m n : Nat) (p : 0 < n) :
    total (fun i => f (i/n) (i%n)) (m*n) = total (fun i => total (f i) n) m := by
  rw [gridTotal]
  apply totalCong
  intro i _
  apply totalCong
  intro j hj
  have e := qrAt (i:=i) (x:=i*n+j) p hj (by rw [Nat.mul_comm])
  rw [← e.left,← e.right]

variable {n : Nat}

theorem separate (p : 0 < n) (f g : Nat → Z) :
    total (fun t => f (t/n)*g (t%n)) (n*n) = total f n * total g n := by
  rw [quotientTotal (fun x y => f x*g y) n n p]
  exact (totalCong _ _ n (fun i _ => totalMul (f i) g n)).trans (totalRight _ _ _)

def leftCopy (n : Nat) (f : Nat → Z) (t : Nat) := f (t/n)
def rightCopy (n : Nat) (f : Nat → Z) (t : Nat) := -f (t%n)
def gap (n : Nat) (f : Nat → Z) (t : Nat) := leftCopy n f t + rightCopy n f t

theorem pairSecond (p : 0 < n) (f : Nat → Z) (e : total f n = num 0) :
    second (n*n) (gap n f) = second (n*n) (leftCopy n f) + second (n*n) (rightCopy n f) := by
  apply secondPlus
  have u := separate p f (fun t => -f t)
  rw [e,zm] at u
  exact u

theorem pairFourth (p : 0 < n) (f : Nat → Z) (e : total f n = num 0) :
    fourth (n*n) (gap n f) = fourth (n*n) (leftCopy n f) + fourth (n*n) (rightCopy n f) +
        6*jointEnergy (n*n) (leftCopy n f) (rightCopy n f) := by
  apply fourthPlus
  · have u := separate p (fun t => cube (f t)) (fun t => -f t)
    rw [totalNeg,e] at u
    exact u.trans (mz _)
  · have v := separate p f (fun t => cube (-f t))
    rw [e,zm] at v
    exact v
#print axioms gridTotal
#print axioms quotientTotal
#print axioms separate
#print axioms pairSecond
#print axioms pairFourth
end SatReview.Gen.Hist.Walsh

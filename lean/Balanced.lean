import MomentSum
namespace SatReview.Gen.Hist
open Names
def Balanced (P D : Nat) (bs : Nat → Box) :=
  0 < D ∧ ∀ h : Nat → Nat,
    sumFirst (fun i => (h (bs i).ul + h (bs i).lr) + (h (bs i).ur + h (bs i).ll)) (D*P) =
      D * four (sumFirst h P)

theorem farSum (N g : Nat) (f : Nat → Nat) (s k : Nat) :
    farCount N g f s k = sumFirst (fun i => bit (prominent N g (f (s+i)))) k := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [farCount,ih,shiftSum]
    apply congrArg (fun x => bit (prominent N g (f s)) + x)
    apply sumCongr
    intro i _
    rw [Nat.succ_add]
    rfl

theorem balancedHits {D P : Nat} {bs : Nat → Box} (bal : Balanced P D bs)
    (N g : Nat) (f : Nat → Nat) :
    hitTotal N g f bs (D*P) = D * four (farCount N g f 0 P) := by
  have h : farCount N g f 0 P = sumFirst (fun i => bit (prominent N g (f i))) P := by
    rw [farSum]
    apply sumCongr
    intro i _
    rw [Nat.zero_add]
  rw [h]
  exact bal.right (fun i => bit (prominent N g (f i)))

theorem fourMul (n : Nat) : four n = 4*n := by
  have e : (2:Nat)*n = n+n := by rw [Nat.succ_mul 1,Nat.one_mul]
  exact (congrArg (fun x => x+x) e.symm).trans (Rank.addProduct 2 2 n).symm

theorem rotateProduct (i j k : Nat) : i*(j*k) = j*(i*k) := by
  rw [← Rank.reassoc,Nat.mul_comm i j,Rank.reassoc]

theorem momentRate {N g A B C L P D : Nat} {f : Nat → Nat} {bs : Nat → Box}
    (bal : Balanced P D bs) (mom : Moments N g A C L f bs (D*P))
    (size : 8*square C ≤ B*L) : 2*P ≤ B*farCount N g f 0 P := by
  have h := hitBound mom
  rw [balancedHits bal,fourMul,Rank.reassoc,rotateProduct (square C) D] at h
  have u := Nat.mul_le_mul_left 2 (Nat.le_of_mul_le_mul_left h bal.left)
  let F := farCount N g f 0 P
  have eq : 2*(square C*(4*F)) = (8*square C)*F := by
    rw [rotateProduct (square C) 4,← Rank.reassoc,← Rank.reassoc]
  rw [eq,← Rank.reassoc] at u
  have v := Nat.le_trans u (Nat.mul_le_mul_right F size)
  rw [Nat.mul_comm (2*P),Nat.mul_comm B L,Rank.reassoc L] at v
  exact Nat.le_of_mul_le_mul_left v mom.positive

#print axioms farSum
#print axioms balancedHits
#print axioms fourMul
#print axioms rotateProduct
#print axioms momentRate
end SatReview.Gen.Hist

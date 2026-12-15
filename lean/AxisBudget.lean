import UniformWitness
namespace SatReview.Gen.Hist.Walsh
open Names
def rowCap (d : Nat) := 4*triples (d+1)
def axisCap (d : Nat) :=
  (d + (7*rowCap d + 2*d)*rowCap d) + (0 + 28*d)

theorem explicitAxisSize (d : Nat) : axisSize (explicitAxis d) ≤ axisCap d := by
  let k := addressWidth d
  let b := table k d
  have t := tabulated (codeTable k (codes k d)) d k
  have w : blockWidth b = d := t.right.left
  have r : b.rows.length ≤ rowCap d := Nat.le_trans (Nat.le_of_eq t.left) (Nat.le_of_lt (widthCost d))
  have h : b.width ≤ rowCap d := Nat.le_of_lt (Nat.lt_trans (expLarge k) (widthCost d))
  have a : fixedSize b ≤ d + (7*rowCap d+2*d)*rowCap d := by
    rw [fixedSize,w]
    exact Nat.add_le_add_left
      (Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left 7 h) _) r) _
  have z : tensorWidth [b] = d := (explicitMoments d).right.right.left
  have u : axisSize [b] = fixedSize b + (0+28*d) := by
    rw [axisSize,z]; rfl
  exact Nat.le_trans (Nat.le_of_eq u) (Nat.add_le_add_right a _)

def pairCap (d : Nat) := axisCap d + (axisCap d + 6*(d*d))

theorem copiesSize (d i : Nat) :
    let ps := copyPairs (explicitAxis d) (explicitAxis d) i
    pairBudget ps ≤ pairCap d * i ∧ outputCount ps = (d*d)*i := by
  induction i with
  | zero => exact ⟨Nat.le_refl _,rfl⟩
  | succ i h =>
    have a := explicitAxisSize d
    have w := (explicitMoments d).right.right.left
    dsimp only
    rw [copyPairs,pairBudget,outputCount,w,Nat.add_zero,h.right,Nat.mul_succ,Nat.mul_succ (d*d),
      Nat.add_comm (pairCap d*i),Nat.add_comm (d*d*i),pairCap,Nat.add_assoc,Nat.add_assoc (axisCap d)]
    exact ⟨Nat.add_le_add a (Nat.add_le_add a (Nat.add_le_add_left h.left _)),rfl⟩
#print axioms explicitAxisSize
#print axioms copiesSize
end SatReview.Gen.Hist.Walsh

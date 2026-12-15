import ExcessStep
namespace SatReview.Gen.Hist
open Names
variable {u v t : Nat} {f : Bits → Bool}

theorem meanStep (h : v ≤ u)
    (r : u*coinTotal t (fun b => bit (f b)) ≤ v*tapes t) (n k : Nat) :
    coinTotal t (fun b => excessSq u v (n+1) (k+bit (f b))) ≤
      (excessSq u v n k + square u)*tapes t := by
  let x := u*k-v*n
  let score := fun b => excessSq u v (n+1) (k+bit (f b))
  let base := excessSq u v n k + square u
  have p := coinMono t (fun b => score b + 2*x*v)
    (fun b => base + (2*x*u)*bit (f b)) (fun b _ => oneMore h n k (f b))
  rw [coinAdd,coinAdd,coinConst,coinConst,coinScale] at p
  have a := Nat.mul_le_mul_left (2*x) r
  rw [← Rank.reassoc,← Rank.reassoc] at a
  have l := Nat.le_trans p (Nat.add_le_add_left a (base*tapes t))
  rw [Nat.add_comm (coinTotal t score),Nat.add_comm (base*tapes t)] at l
  exact plusCancel l

theorem tapeParts (a b : Bits) (k : Nat) (h : a.length = k) :
    (a ++ b).take k = a ∧ (a ++ b).drop k = b := by
  cases h
  induction a with
  | nil => exact ⟨rfl,rfl⟩
  | cons x a ih => exact ⟨congrArg (List.cons x) ih.left,ih.right⟩

def markCount (t : Nat) (f : Bits → Bool) : Nat → Bits → Nat
  | 0, _ => 0
  | n+1, b => markCount t f n (b.drop t) + bit (f (b.take t))

theorem manyStep (h : v ≤ u)
    (r : u*coinTotal t (fun b => bit (f b)) ≤ v*tapes t) (n : Nat) :
    coinTotal (n*t) (fun b => excessSq u v n (markCount t f n b)) ≤
      (n*square u)*tapes (n*t) := by
  induction n with
  | zero =>
    rw [Nat.zero_mul,Nat.zero_mul,Nat.zero_mul,coinTotal,markCount,excessSq,Nat.mul_zero,Nat.mul_zero]
    exact Nat.le_refl _
  | succ n ih =>
    let g := fun b => excessSq u v n (markCount t f n b)
    let next := fun a b => excessSq u v (n+1) (markCount t f n b + bit (f a))
    rw [Nat.succ_mul n t,Nat.add_comm (n*t),coinSplit]
    have e := coinEq t
      (fun a => coinTotal (n*t) (fun b => excessSq u v (n+1) (markCount t f (n+1) (a ++ b))))
      (fun a => coinTotal (n*t) (next a)) (by
        intro a ha
        apply coinEq
        intro b _
        rw [markCount,(tapeParts a b t ha).left,(tapeParts a b t ha).right])
    rw [e,coinSwap t (n*t) next]
    have p := coinMono (n*t) (fun b => coinTotal t (fun a => next a b))
      (fun b => (g b + square u)*tapes t) (fun b _ => meanStep h r n (markCount t f n b))
    apply Nat.le_trans p
    have l := coinEq (n*t) (fun b => (g b + square u)*tapes t)
      (fun b => tapes t*(g b + square u)) (fun b _ => Nat.mul_comm _ _)
    rw [l,coinScale,coinAdd,coinConst,tapeMul,rotateProduct ((n+1)*square u),
      Nat.succ_mul n (square u),Rank.addProduct]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right ih _)
#print axioms meanStep
#print axioms tapeParts
#print axioms manyStep
end SatReview.Gen.Hist

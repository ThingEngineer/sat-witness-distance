import CenteredBits
namespace SatReview.Gen.Hist
open Names
variable {P m n K : Nat} {f : Nat → Nat}

theorem halfMove {g : Nat → Nat} (h : HalfMass K P f)
    (e : ∀ i, f i = g i) : HalfMass K P g := by
  unfold HalfMass at *
  rw [← sumCongr f g P (fun i _ => e i)]
  exact h

theorem halfSum (F : Nat → Nat → Nat) (h : ∀ i, i < m → HalfMass K P (F i)) :
    HalfMass (m*K) P (fun t => sumFirst (fun i => F i t) m) := by
  unfold HalfMass
  rw [transpose (fun t i => F i t),← scaleSum]
  exact (sumCongr _ (fun _ => P*K) m (fun i l => h i l)).trans
    ((addConst (P*K) m).trans (rotateProduct m P K))

theorem halfGrid (F : Nat → Nat → Nat → Nat)
    (h : ∀ i j, i < m → j < n → HalfMass K P (F i j)) :
    HalfMass (m*n*K) P (fun t => sumFirst (fun i => sumFirst (fun j => F i j t) n) m) := by
  rw [Rank.reassoc]
  exact halfSum (fun i t => sumFirst (fun j => F i j t) n)
    (fun i hi => halfSum (F i) (fun j hj => h i j hi hj))

theorem globalCenter (hm : 0 < m) (hn : 0 < n)
    (h : ∀ s, s < m*n → HalfMass K (m*n) (fun t => f (mix n s t))) :
    HalfMass K (m*n) f := by
  have a := halfSum (m:=m*n) (fun s t => f (mix n s t)) h
  unfold HalfMass at *
  rw [transpose (fun t s => f (mix n s t)),mixedSum f m n hn,rotateProduct] at a
  exact Nat.le_antisymm (Nat.le_of_mul_le_mul_left (Nat.le_of_eq a) (Nat.mul_pos hm hn))
    (Nat.le_of_mul_le_mul_left (Nat.le_of_eq a.symm) (Nat.mul_pos hm hn))

#print axioms halfMove
#print axioms halfSum
#print axioms halfGrid
#print axioms globalCenter
end SatReview.Gen.Hist

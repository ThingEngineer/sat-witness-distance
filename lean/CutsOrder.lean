import PatchProof
namespace SatReview.Gen.Hist.VM.Cuts
open Names Iso Aff
structure Ratio where
  num : Nat
  den : Nat
  pos : 0 < den

def lt (x y : Ratio) := x.num*y.den < y.num*x.den
def le (x y : Ratio) := x.num*y.den ≤ y.num*x.den
def half : Ratio := ⟨1,2,by decide⟩
def one : Ratio := ⟨1,1,by decide⟩
def zero : Ratio := ⟨0,1,by decide⟩
def between (x y : Ratio) : Ratio := ⟨x.num+y.num,x.den+y.den,
  Nat.lt_of_lt_of_le x.pos (Nat.le_add_right _ _)⟩
theorem middle {x y : Ratio} (h : lt x y) : lt x (between x y) ∧ lt (between x y) y := by
  unfold lt between
  dsimp only
  rw [Nat.mul_add,Rank.addProduct,Rank.addProduct,Nat.mul_add]
  exact ⟨Nat.add_lt_add_left h _,Nat.add_lt_add_right h _⟩

theorem thenLt {x y z : Ratio} (a : le x y) (b : lt y z) : lt x z := by
  have p := Nat.mul_le_mul_left z.den a
  have q := Nat.mul_lt_mul_of_pos_left b x.pos
  rw [rotateProduct z.den x.num,Nat.mul_comm z.den y.den,rotateProduct x.num y.den,
    rotateProduct z.den y.num,Nat.mul_comm z.den x.den,rotateProduct y.num x.den] at p
  rw [rotateProduct x.den z.num,Nat.mul_comm x.den y.den,rotateProduct z.num y.den] at q
  cases Nat.lt_or_ge (x.num*z.den) (z.num*x.den) with
  | inl h => exact h
  | inr h => exact False.elim (Nat.not_le_of_gt (Nat.lt_of_le_of_lt p q)
      (Nat.mul_le_mul_left y.den h))
#print axioms middle
#print axioms thenLt
end SatReview.Gen.Hist.VM.Cuts

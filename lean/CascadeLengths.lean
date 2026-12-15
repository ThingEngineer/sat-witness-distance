import CascadeKeys
namespace SatReview.Gen.Hist.VM.Cascade
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
theorem productShort (xs ys : Signals) (i n : Nat)
    (l : (Tensor.patch xs ys i).next ≤ n) : short (Tensor.patch xs ys i).value n := by
  refine ⟨?_,patchKeys xs ys i n l⟩
  rw [Tensor.patchSize] at l
  have h : (Tensor.patch xs ys i).value.length = xs.length*ys.length :=
    (productPatch xs ys i).left
  rw [h]
  have k := Nat.mul_le_mul_right (xs.length*ys.length) (by decide : 1 ≤ 4)
  rw [Nat.one_mul] at k
  exact Nat.le_trans k (Nat.le_trans (Nat.le_add_left _ _) l)
def span (n : Nat) := (2*(2*n)+2)*n+1
theorem bounded {xs : Signals} {n : Nat} (h : short xs n) :
    (outputBits xs []).length ≤ Cascade.span n := by
  have t (ys : Signals) (e : Small ys (2*n)) :
      (outputBits ys []).length ≤ (2*(2*n)+2)*ys.length+1 := by
    induction ys with
    | nil => rw [List.length_nil,Nat.mul_zero]; exact Nat.le_refl _
    | cons y ys ih =>
      rw [outputLen,List.length_cons,Nat.mul_succ,Nat.add_comm (_*ys.length),Nat.add_assoc (2*(2*n)+2)]
      have k := Nat.add_le_add (Nat.succ_le_succ (Nat.mul_le_mul_left 2 (e y (.head _))))
        (ih (fun z v => e z (.tail _ v)))
      have u := Nat.succ_le_succ k
      rw [Nat.succ_add (2*(2*n)+1)]
      exact u
  exact Nat.le_trans (t xs h.right) (Nat.succ_le_succ (Nat.mul_le_mul_left _ h.left))
theorem enough {b : Gen.Block} {xs : Signals} {n : Nat}
    (l : b.width*(n+1) ≤ xs.length) : b.width ≤ xs.length := by
  rw [Nat.mul_succ] at l
  exact Nat.le_trans (Nat.le_add_left _ _) l
theorem fewer {b : Gen.Block} {xs : Signals} {n : Nat}
    (l : b.width*(n+1) ≤ xs.length) : b.width*n ≤ (xs.drop b.width).length := by
  have e := (Duplex.len xs _ (enough l)).right
  rw [Nat.mul_succ] at l
  exact Duplex.cancel (Nat.le_trans l (Nat.le_of_eq e.symm))
#print axioms productShort
#print axioms bounded
#print axioms enough
#print axioms fewer
end SatReview.Gen.Hist.VM.Cascade

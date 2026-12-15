import FrameProduct
namespace SatReview.Gen.Hist
open Names
def blockBound (C : Nat) (b : Block) :=
  frameBound C (2^b.width) (blockWidth b) (blockEntry b)

def blockFrames (C : Nat) (bs : Axis) := Every (blockBound C) bs

theorem blockOrder (b : Block) (bs : Axis) :
    FactorOrder (blockEntry b) (tensorEntry bs) (tensorEntry (b::bs))
      (2^b.width) (2^bitsUsed bs) (blockWidth b) (tensorWidth bs) := by
  intro i k j r _ hk _ hr
  have e := qrAt (i:=i) (x:=i*tensorWidth bs+k)
    (Nat.lt_of_le_of_lt (Nat.zero_le _) hk) hk (by rw [Nat.mul_comm])
  have t := qrAt (i:=j) (x:=j*2^b.width+r) (powPos _) hr (by rw [Nat.mul_comm])
  rw [tensorEntry,← e.left,← e.right,← t.left]
  unfold blockEntry
  rw [← t.right,Nat.mod_eq_of_lt hr]

theorem axisFrame {C : Nat} {bs : Axis} (p : blockFrames C bs) :
    frameBound (C^bs.length) (2^bitsUsed bs) (tensorWidth bs) (tensorEntry bs) := by
  induction bs with
  | nil => exact emptyFrame
  | cons b bs ih =>
    rw [usedCons,tensorWidth,List.length_cons,Nat.pow_succ,powJoin,Nat.mul_comm (2^b.width),
      Nat.mul_comm _ C]
    exact frameProduct p.left (ih p.right) (blockOrder b bs)

theorem remDigits {s t p : Nat} (h : lowSame p s t) : s%2^p = t%2^p := by
  apply digitsInject _ _ p
  · intro j hj
    rw [modDigit _ _ _ hj,modDigit _ _ _ hj,h j hj]
  · rw [shiftSmall _ _ (Nat.mod_lt _ (powPos _)),shiftSmall _ _ (Nat.mod_lt _ (powPos _))]

theorem tailDigits (s p j : Nat) : digit s (p+j) = digit (s/2^p) j := by
  have h := highDigit p (s/2^p) (s%2^p) j (Nat.mod_lt _ (powPos p))
  rw [asGrid] at h
  exact h

theorem tensorDigits (x : Axis) (i s t : Nat) (h : lowSame (bitsUsed x) s t) :
    tensorEntry x i s = tensorEntry x i t := by
  induction x generalizing i s t with
  | nil => rfl
  | cons b bs ih =>
    unfold lowSame at h
    rw [usedCons] at h
    have u : lowSame b.width s t := fun j hj =>
      h _ (Nat.lt_of_lt_of_le hj (Nat.le_add_right _ _))
    have v : lowSame (bitsUsed bs) (s/2^b.width) (t/2^b.width) := by
      intro j hj
      rw [← tailDigits,← tailDigits,h _ (Nat.add_lt_add_left hj b.width)]
    rw [tensorEntry,tensorEntry,ih _ _ _ v]
    unfold blockEntry
    rw [remDigits u]

#print axioms blockOrder
#print axioms axisFrame
#print axioms remDigits
#print axioms tailDigits
#print axioms tensorDigits
end SatReview.Gen.Hist

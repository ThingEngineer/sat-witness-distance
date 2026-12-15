import ChunkDigits
namespace SatReview.Gen.Hist
open Names
variable {p n i a b : Nat}

def oneChunk (p n : Nat) (f : Nat → Nat) :=
  ∃ j, j < n ∧ ∀ s t, agreeBits p (p*j) s t → f s = f t

theorem oneSpot (f : Nat → Nat) (l : i < n) (e : f i = a)
    (rest : ∀ j, j < n → j ≠ i → f j = b) :
    sumFirst f n = a + (n-1)*b := by
  have u := sumCongr (fun j => f j + b*hit j i) (fun j => a*hit j i + b) n (by
    intro j hj
    dsimp only
    cases decEq j i with
    | isTrue v => rw [v,e,yesHit,Nat.mul_one,Nat.mul_one]
    | isFalse v => rw [rest j hj v,noHit j i (Ne.symm v),Nat.mul_zero,Nat.mul_zero,Nat.zero_add,Nat.add_zero])
  rw [addSums,addSums,scaleSum,scaleSum,hitSum,if_pos l,Nat.mul_one,Nat.mul_one,addConst] at u
  have t : Nat.succ (n-1) = n := (Nat.add_comm _ _).trans (widthSplit (Nat.lt_of_le_of_lt (Nat.zero_le i) l))
  have q : n*b = (n-1)*b + b := by rw [← Nat.succ_mul,t]
  rw [q,← Nat.add_assoc] at u
  rw [Nat.add_comm _ b,Nat.add_comm _ b] at u
  exact Nat.le_antisymm (plusCancel (Nat.le_of_eq u)) (plusCancel (Nat.le_of_eq u.symm))

theorem oneChunkSum {f : Nat → Nat} (a : oneChunk p n f) (t : Nat) :
    sumFirst (fun i => f (placeChunk p i (unpackBlocks (2^p) n t i))) n =
      f t + (n-1)*f 0 := by
  cases a with
  | intro i h =>
    apply oneSpot (fun i => f (placeChunk p i (unpackBlocks (2^p) n t i))) h.left (h.right _ _ (placedHere t h.left))
    intro j l ne
    exact h.right _ _ (placedElse (blockLow t l) ne)

theorem chunkTotal {c : Nat} (F : Nat → Nat → Nat)
    (h : ∀ k, k < c → oneChunk p n (F k)) (t : Nat) :
    sumFirst (fun i => sumFirst (fun k => F k (placeChunk p i (unpackBlocks (2^p) n t i))) c) n =
    sumFirst (fun k => F k t) c + (n-1)*sumFirst (fun k => F k 0) c := by
  rw [transpose,← scaleSum,← addSums]
  exact sumCongr _ _ _ (fun k l => oneChunkSum (h k l) t)
#print axioms oneSpot
#print axioms oneChunkSum
#print axioms chunkTotal
end SatReview.Gen.Hist

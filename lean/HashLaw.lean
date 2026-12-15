import AffinePair
namespace SatReview.Gen.Hist.Iso
open Names
theorem coinRight (n k : Nat) (f : Bits → Nat) :
    coinTotal n (fun b => f b*k) = coinTotal n f*k := by
  rw [coinEq n _ (fun b => k*f b) (fun b _ => Nat.mul_comm (f b) k),coinScale,Nat.mul_comm]

theorem splitProduct (n l : Nat) (f g : Bits → Nat) :
    coinTotal (n+l) (fun b => f (b.take n)*g (b.drop n)) = coinTotal n f * coinTotal l g := by
  rw [coinSplit,← coinRight]
  apply coinEq
  intro a h
  dsimp only
  rw [← coinScale]
  apply coinEq
  intro b _
  dsimp only
  rw [(tapeParts a b _ h).left,(tapeParts a b _ h).right]

theorem bitProd (p q : Bool) : bit (p && q) = bit p*bit q := by cases p <;> cases q <;> rfl

def passBit (n j : Nat) (x : Assignment) (b : Bits) := bit (passes n j b x)

theorem firstHash (n j : Nat) (x : Assignment) :
    2^j * coinTotal (hashBits n j) (passBit n j x) = tapes (hashBits n j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have u := splitProduct (n+1) (hashBits n j) (fun a => bit (row n x a)) (passBit n j x)
    rw [hashBits,tapeMul,Nat.pow_succ,Nat.mul_comm (2^j)]
    rw [coinEq _ _ (fun b => bit (row n x (b.take (n+1)))*passBit n j x (b.drop (n+1)))
      (fun b _ => (show passBit n (j+1) x b = _ from bitProd _ _)),u,mulPair,oneRow,ih]

def passBoth (n j : Nat) (x y : Assignment) (b : Bits) := passBit n j x b * passBit n j y b

theorem secondHash {n : Nat} (j : Nat) {x y : Assignment} (h : ¬ agree n x y) :
    square (2^j) * coinTotal (hashBits n j) (passBoth n j x y) = tapes (hashBits n j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    let f := fun b => bit (row n x b)*bit (row n y b)
    have e (b : Bits) : passBoth n (j+1) x y b = f (b.take (n+1))*passBoth n j x y (b.drop (n+1)) :=
      by
        unfold passBoth passBit
        rw [passes,passes,bitProd,bitProd,mulPair]
    have r : square 2*coinTotal (n+1) f = tapes (n+1) := jointRow h
    rw [hashBits,tapeMul,Nat.pow_succ,Nat.mul_comm (2^j),sqScale,
      coinEq _ _ _ (fun b _ => e b),splitProduct (n+1) _ f,mulPair,r,ih]
#print axioms coinRight
#print axioms splitProduct
#print axioms bitProd
#print axioms firstHash
#print axioms secondHash
end SatReview.Gen.Hist.Iso

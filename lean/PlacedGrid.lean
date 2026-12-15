import LocateSite
namespace SatReview.Gen.Hist
open Names
variable {p j v t : Nat}

structure InGrid (p : Nat) (b : Box) : Prop where
  ul : b.ul < 2^p
  ur : b.ur < 2^p
  ll : b.ll < 2^p
  lr : b.lr < 2^p

theorem mixSmall (m n x y : Nat) (h : 0 < n) (l : x < m*n) : mix n x y < m*n := by
  rw [Nat.mul_comm] at l
  exact rowMajor (earlyQuot h l) (Nat.mod_lt y h)

theorem boundedRectangle (m n : Nat) (r : m*n = 2^p)
    (h : 0 < n) (l : j < (m*n)*(m*n)) : InGrid p (rectangle (m*n) n j) := by
  have z : 0 < m*n := by rw [r]; exact powPos _
  have a := earlyQuot z l
  have b := Nat.mod_lt j z
  exact ⟨Nat.lt_of_lt_of_eq a r,Nat.lt_of_lt_of_eq (mixSmall m n _ _ h a) r,
    Nat.lt_of_lt_of_eq (mixSmall m n _ _ h b) r,Nat.lt_of_lt_of_eq b r⟩

def placedCharge (d : Input) (z : Word (owners d).length) (p j k v : Nat) :=
  chargeAt d z k (placeChunk p j v)

theorem fixedPlaced {d : Input} {k r : Nat}
    (l : LayoutOK d) (z : Word (owners d).length) (e : j ≠ r)
    (q : readsOnly d p r k) (a : v < 2^p) (b : t < 2^p) :
    placedCharge d z p j k v = placedCharge d z p j k t := by
  apply sameCost z ((evenRoot l _).trans (evenRoot l _).symm)
  intro _
  exact (q _ _ (placedElse a e)).trans (q _ _ (placedElse b e)).symm

theorem quietPlaced {d : Input} {k r : Nat} {b : Box}
    (l : LayoutOK d) (z : Word (owners d).length) (h : InGrid p b)
    (e : j ≠ r) (q : readsOnly d p r k) :
    diag (placedCharge d z p j k) b = off (placedCharge d z p j k) b :=
  eitherLine _ _ (Or.inr ⟨fixedPlaced l z e q h.ul h.ur,fixedPlaced l z e q h.ll h.lr⟩)
#print axioms mixSmall
#print axioms boundedRectangle
#print axioms fixedPlaced
#print axioms quietPlaced
end SatReview.Gen.Hist

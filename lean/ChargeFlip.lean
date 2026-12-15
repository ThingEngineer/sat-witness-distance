import Tight
namespace SatReview.Gen.Hist
open Names
def credit (k p q P N S : Nat) := (p*P+q*N)*S^k
def allowed (k p q P N S w : Nat) :=
  credit k q p P N S + square w*billPower k (delta P N) S

theorem positivePair (a c b R k : Nat) :
    let X := square (delta (a+b) c)+R
    let Y := square (delta a (c+b))+R
    Tight k (credit k b 0 (a+b) c X + credit k 0 b a (c+b) Y)
      (allowed k b 0 (a+b) c X b + allowed k 0 b a (c+b) Y b) := by
  intro X Y
  have l := tightScale b (tightSlope a c b R k)
  unfold allowed credit
  rw [Nat.zero_mul,Nat.zero_mul,Nat.zero_mul,Nat.zero_mul,Nat.zero_add,Nat.zero_add,Nat.add_zero,Nat.add_zero,
    swapPair (b*c*X^k)]
  rw [Nat.mul_add b,Nat.mul_add b (c*(square (delta (a+b) c)+R)^k+a*(square (delta a (c+b))+R)^k),Nat.mul_add b (c*(square (delta (a+b) c)+R)^k),
    ← Rank.reassoc b (a+b),← Rank.reassoc b (c+b),← Rank.reassoc b c,
    ← Rank.reassoc b a,← Rank.reassoc b b,Nat.mul_add (b*b)] at l
  exact l

theorem chargePair (a c b p q R k : Nat) (h : (p = b ∧ q = 0) ∨ (p = 0 ∧ q = b)) :
    let X := square (delta (a+p) (c+q))+R
    let Y := square (delta (a+q) (c+p))+R
    Tight k (credit k p q (a+p) (c+q) X + credit k q p (a+q) (c+p) Y)
      (allowed k p q (a+p) (c+q) X b + allowed k q p (a+q) (c+p) Y b) := by
  cases h with
  | inl e =>
    rw [e.left,e.right]
    exact positivePair a c b R k
  | inr e =>
    rw [e.left,e.right]
    dsimp only
    rw [Nat.add_comm (credit _ _ _ _ _ _),Nat.add_comm (allowed _ _ _ _ _ _ _)]
    exact positivePair a c b R k

def paidAt (w : Coeff) (d n k i t : Nat) (u : Draw) :=
  credit k (entryPart w u i t true) (entryPart w u i t false)
    (rowSide w d u t true) (rowSide w d u t false) (sumEnergy w d n u)
def owedAt (w : Coeff) (d n k i t : Nat) (u : Draw) :=
  allowed k (entryPart w u i t true) (entryPart w u i t false)
    (rowSide w d u t true) (rowSide w d u t false) (sumEnergy w d n u) (massAt w i)

theorem entryPure {w : Coeff} {d i K : Nat} (h : direction d K w)
    (hi : i < d) (u : Draw) (t : Nat) :
    let p := entryPart w u i t true
    let q := entryPart w u i t false
    let b := massAt w i
    (p = b ∧ q = 0) ∨ (p = 0 ∧ q = b) := by
  have z (a : Nat) : delta 0 a = a ∧ delta a 0 = a := gapEq (Nat.zero_add a)
  dsimp only [entryPart,massAt]
  cases h.right i hi with
  | inl e =>
    rw [e,(z _).left]
    cases u t i
    · exact Or.inl ⟨rfl,e⟩
    · exact Or.inr ⟨e,rfl⟩
  | inr e =>
    rw [e,(z _).right]
    cases u t i
    · exact Or.inr ⟨e,rfl⟩
    · exact Or.inl ⟨rfl,e⟩

theorem averageEntry {w : Coeff} {d n i t K : Nat} (k : Nat) (h : direction d K w)
    (hi : i < d) (ht : t < n) :
    Tight k ((matrixSpace d n).total (paidAt w d n k i t))
      ((matrixSpace d n).total (owedAt w d n k i t)) := by
  apply tightPair _ _ _ (flipPermutes hi ht)
  intro u
  cases flippedRow w u hi t true with
  | intro a l =>
    cases flippedRow w u hi t false with
    | intro c r =>
      cases flippedEnergy w u i d ht with
      | intro R v =>
        have eq (z : Draw) : rowGap w d z t = delta (rowSide w d z t true) (rowSide w d z t false) := rfl
        unfold paidAt owedAt
        rw [v.left,v.right,eq,eq,l.left,l.right,r.left,r.right,
          flippedEntry w u i t true,flippedEntry w u i t false]
        exact chargePair a c _ _ _ R k (entryPure h hi u t)

#print axioms positivePair
#print axioms chargePair
#print axioms entryPure
#print axioms averageEntry
end SatReview.Gen.Hist

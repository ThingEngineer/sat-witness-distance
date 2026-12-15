import PadSource
namespace SatReview.Gen.Hist
open Names
def findDepth (C t : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => if t ≤ C^i then findDepth C t i else i+1

theorem depthBounds {t C : Nat} (tp : 0 < t) (p : 0 < C) (k : Nat) (l : t ≤ C^k) :
    t ≤ C^(findDepth C t k) ∧ C^(findDepth C t k) ≤ C*t := by
  have a : 1 ≤ C*t := Nat.mul_pos p tp
  induction k with
  | zero => exact ⟨l,a⟩
  | succ k ih =>
    rw [findDepth]
    cases Nat.lt_or_ge (C^k) t with
    | inr g => rw [if_pos g]; exact ih g
    | inl g =>
      rw [if_neg (Nat.not_le_of_gt g)]
      refine ⟨l,?_⟩
      rw [Nat.pow_succ,Nat.mul_comm _ C]
      exact Nat.mul_le_mul_left _ (Nat.le_of_lt g)

def inputSize {n : Nat} (g : CNF n) := n+2+g.length
def heightFor (s : Nat) {n : Nat} (g : CNF n) :=
  findDepth (2^s) (inputSize g) (inputSize g) + 1

theorem depthFor {s n : Nat} (sp : 0 < s) (g : CNF n) :
    let C := 2^s
    let h := heightFor s g
    inputSize g ≤ C^(h-1) ∧ C^h ≤ C*C*inputSize g := by
  have p := powPos s
  have tp : 0 < inputSize g := Nat.lt_of_lt_of_le (Nat.zero_lt_succ _) (Nat.le_add_right _ _)
  have e : inputSize g ≤ (2^s)^(inputSize g) := by
    have u := Nat.mul_le_mul_right (inputSize g) sp
    rw [Nat.one_mul] at u
    rw [powerRepeat]
    exact Nat.le_trans u (Nat.le_trans (Nat.le_succ _) (powerLower _))
  have a := depthBounds tp p _ e
  refine ⟨a.left,?_⟩
  unfold heightFor
  rw [Nat.pow_succ,Nat.mul_comm _ (2^s),Rank.reassoc]
  exact Nat.mul_le_mul_left _ a.right

theorem rankRoom {b : Block} {s L : Nat} (h : SizedBlock b s L) (sp : 20 ≤ s) (l : L ≤ s) :
    1+(1+(b.width+b.width)) ≤ 2^s := by
  have m : s ≤ s*s := by
    have v := Nat.mul_le_mul_right s (Nat.le_trans (show 1 ≤ 20 from by decide) sp)
    rw [Nat.one_mul] at v
    exact v
  have g := Nat.le_trans h.width (Nat.add_le_add (Nat.mul_le_mul_left s l) m)
  have a : 1+b.width ≤ 2*(s*s+13) := by
    rw [Nat.mul_add,twiceN (s*s),Nat.add_comm]
    exact Nat.add_le_add g (by decide)
  have u := Nat.mul_le_mul_left 2 a
  rw [twiceN (1+b.width),swapPair,Nat.add_assoc 1 1] at u
  rw [← Rank.reassoc 2] at u
  exact Nat.le_trans u (Nat.le_trans (Nat.mul_le_mul_right _
    (show 4 ≤ 1024 from by decide)) (rowRoom s sp))

def extraFor (n : Nat) (x : Axis) := n+(bitsUsed x+bitsUsed x)
def enoughPad (n : Nat) (x : Axis) : n ≤ extraFor n x+1 :=
  Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _)
theorem fitPad (n : Nat) (x : Axis) : pairLength x ≤ extraFor n x+1 := by
  unfold pairLength extraFor
  rw [Nat.add_comm 1]
  exact Nat.succ_le_succ (Nat.le_add_left _ _)

theorem wordRoom {b : Block} {s L n : Nat} (r : SizedBlock b s L)
    (p : 20 ≤ s) (l : L ≤ s) (g : CNF n) :
    let x := repeated b (heightFor s g)
    extraFor n x+1+2 ≤ (2^s)^(heightFor s g) := by
  let k := findDepth (2^s) (inputSize g) (inputSize g)
  have sp : 0 < s := Nat.lt_of_lt_of_le (by decide) p
  have a : n+2 ≤ (2^s)^k := Nat.le_trans (Nat.le_add_right _ _) (depthFor sp g).left
  have u : k+1 ≤ (2^s)^k := by
    have v := Nat.mul_le_mul_right k sp
    rw [Nat.one_mul] at v
    rw [powerRepeat]
    exact Nat.le_trans (Nat.succ_le_succ v) (powerLower _)
  have v := Nat.mul_le_mul_left (b.width+b.width) u
  have z := Nat.add_le_add a (Nat.add_le_add (Nat.le_trans (Nat.zero_lt_succ _) u) v)
  have w := Nat.mul_le_mul_right ((2^s)^k) (rankRoom r p l)
  rw [Rank.addProduct,Rank.addProduct 1,Nat.one_mul] at w
  have q := Nat.le_trans z w
  rw [Nat.mul_comm (2^s),← Nat.pow_succ,Rank.addProduct] at q
  dsimp only
  unfold extraFor
  rw [(repeatShape b _).right.right,Nat.add_right_comm _ 1 2,
    Nat.add_right_comm n _ 2,Nat.add_assoc (n+2),Nat.add_comm (_+b.width*heightFor s g) 1]
  exact q

#print axioms depthBounds
#print axioms depthFor
#print axioms rankRoom
#print axioms fitPad
#print axioms wordRoom
end SatReview.Gen.Hist

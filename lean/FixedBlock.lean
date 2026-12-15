import FrameSize
namespace SatReview.Gen.Hist
open Names
structure SizedBlock (B : Block) (s L : Nat) : Prop where
  passed : testedBlock B
  rows : B.rows.length = 2^B.width
  cols : blockWidth B = (2^s)^L
  width : B.width ≤ s*L+s

theorem sizedBlock {s L : Nat} (h : 20 ≤ s) (l : L ≤ s) :
    ∃ B, SizedBlock B s L ∧
      ∃ j, B.width = j+1 ∧ 512*2^(s*L)*(s*L+13) ≤ 2^j ∧
        ∀ i, i < j → 2^i < 512*2^(s*L)*(s*L+13) := by
  cases leastCover _ _ (rowBudget h l) with
  | intro j u =>
    have p : 0 < s*L+13 := Nat.zero_lt_succ _
    have g : 5000*2^(s*L) ≤ 2^(s*L+13) := by
      rw [powerSum,Nat.mul_comm]
      exact Nat.mul_le_mul_left _ (by decide)
    cases manuscriptFrame (powPos _) p g u.right.left with
    | intro B v =>
      have a := Nat.add_le_add_right u.left 1
      have z : 1 ≤ s := Nat.le_trans (by decide) h
      rw [Nat.add_assoc,Nat.add_comm (s-1),widthSplit z] at a
      have w : B.width ≤ s*L+s := Nat.le_trans (Nat.le_of_eq v.left) a
      have r : B.rows.length = 2^B.width := by rw [v.left]; exact v.right.left
      exact ⟨B,⟨v.right.right.right.left,r,v.right.right.left.trans
        (powerRepeat 2 s L).symm,w⟩,j,v.left,u.right⟩

def repeated (b : Block) : Nat → Axis
  | 0 => []
  | h+1 => b::repeated b h

theorem repeatShape (b : Block) (h : Nat) :
    (repeated b h).length = h ∧ tensorWidth (repeated b h) = (blockWidth b)^h ∧
    bitsUsed (repeated b h) = b.width*h := by
  induction h with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ h ih =>
    rw [repeated,List.length_cons,tensorWidth,usedCons,ih.left,ih.right.left,ih.right.right,
      Nat.pow_succ,Nat.mul_succ,Nat.mul_comm (blockWidth b),Nat.add_comm b.width]
    exact ⟨rfl,rfl,rfl⟩

theorem repeatTest {b : Block} {s L h : Nat} (p : SizedBlock b s L) (hp : 0 < h) :
    testedAxis (repeated b h) := by
  have g (n : Nat) : Every (fun b : Block => b.rows.length = 2^b.width ∧ testedBlock b)
      (repeated b n) := by
    induction n with
    | zero => exact True.intro
    | succ n ih => exact ⟨⟨p.rows,p.passed⟩,ih⟩
  cases h with
  | zero => exact False.elim (Nat.not_lt_zero _ hp)
  | succ n => exact ⟨rfl,g _⟩

#print axioms sizedBlock
#print axioms repeatShape
#print axioms repeatTest
end SatReview.Gen.Hist

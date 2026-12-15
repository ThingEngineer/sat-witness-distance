import RoundMoments
namespace SatReview.Gen.Hist
open Names
theorem scaleK (d : Nat) : square (1000*d) = 1000000*square d := sqScale _ _

theorem absorbFirst {x y : Nat}
    (h : 1000000*x ≤ 2*(1024*(2*(1000000*y+x))+x)) :
    x ≤ 10000*y := by
  have e : 2*(1024*(2*(1000000*y+x))+x) = 4098*x+4096000000*y := by
    rw [Nat.mul_add,← Rank.reassoc 2 1024,← Rank.reassoc,
        Nat.mul_add,← Rank.reassoc,Nat.add_comm _ (4096*x),Nat.add_right_comm,
        ← Rank.addProduct]
  rw [e] at h
  have l : 4098*x+500000*x ≤ 1000000*x := by
    rw [← Rank.addProduct]
    exact Nat.mul_le_mul_right x (by decide)
  have k := plusCancel (Nat.le_trans l h)
  have u : 500000*x ≤ 500000*(10000*y) := by
    rw [← Rank.reassoc]
    exact Nat.le_trans k (Nat.mul_le_mul_right y (show 4096000000 ≤ 500000*10000 from by decide))
  exact Nat.le_of_mul_le_mul_left u (by decide)

theorem absorbSecond {x : Nat} :
    2*(16*(2*(1000000*x+x))+x) ≤ 100*(1000000*x) := by
  have e : 1000000*x+x = 1000001*x := (Nat.succ_mul _ _).symm
  rw [e,← Rank.reassoc 2,← Rank.reassoc 16]
  have g (a : Nat) : a*x+x = (a+1)*x := (Nat.succ_mul _ _).symm
  rw [g,← Rank.reassoc,← Rank.reassoc]
  rw [← Rank.reassoc 100]
  exact Nat.mul_le_mul_right x (show 64000066 ≤ 100000000 from by decide)

#print axioms scaleK
#print axioms absorbFirst
#print axioms absorbSecond
end SatReview.Gen.Hist

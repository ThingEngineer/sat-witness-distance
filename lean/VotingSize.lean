import AxisBudget
namespace SatReview.Gen.Hist.Walsh
open Names
-- A sum of fixed powers, products and sums of n and c for fixed q, L and d = (n+2+c)^8.
def sizeCap (q : Chance) (n c d L : Nat) :=
  (n+2) + (periodCap d L + (c + (periodCap d L + (limitFor q n +
    (pairCap d * square L + (d*d)*square L)))))

theorem sizeBound {e : Nat} (q : Chance) (g : CNF (e+1)) (d L : Nat) :
    votingScale q (instanceFor g d L) ≤ sizeCap q (e+1) g.length d L := by
  let base := instanceFor g d L
  have p : 2^base.r ≤ periodCap d L := by rw [packedBits]; exact periodBound d L
  have r := Nat.le_trans (Nat.le_of_lt (expLarge base.r)) p
  have t := copiesSize d (square L)
  have s : base.source.length ≤ g.length := Nat.le_of_eq (sourceSize g)
  have a : stageCap q base ≤ limitFor q (e+1) := Nat.le_refl _
  exact Nat.add_le_add (Nat.le_refl (base.w)) (Nat.add_le_add r (Nat.add_le_add s
    (Nat.add_le_add p (Nat.add_le_add a (Nat.add_le_add t.left (Nat.le_of_eq t.right))))))

theorem liftBoundAt {x b D c k : Nat} (p : PolyAt b c k x) (h : b ≤ D) :
    PolyAt D c k x := Nat.le_trans p (Nat.mul_le_mul_left c (powBaseLe h k))

theorem stageSizes {e : Nat} (q : Chance) (g : CNF (e+1)) (d L : Nat) (t : HistoryState)
    (h : shrinking q (instanceFor g d L) t) :
    let x := atStage (instanceFor g d L) t
    let D := sizeCap q (e+1) g.length d L
    PolyAt D 2396 14 (owners x).length ∧
    PolyAt D packetFactor 28 ((restrictedPacket x).length+1) := by
  have b := sizeBound q g d L
  have s := fitsScale q (instanceFor g d L)
  exact ⟨liftBoundAt (scaleVote s h) b,liftBoundAt (votePacket s h) b⟩
#print axioms sizeBound
#print axioms liftBoundAt
#print axioms stageSizes
end SatReview.Gen.Hist.Walsh

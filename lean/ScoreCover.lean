import AddressProduct
namespace SatReview.Gen.Hist
open Names
variable {m L N H : Nat} {d : Input} {z : Word (owners d).length} {w : Nat → Nat → Nat}

def matchesBand (d : Input) (z : Word (owners d).length) (m L N : Nat)
    (w : Nat → Nat → Nat) :=
  ∀ j, j < 2^(d.r-1) →
    band (owners d).length (errorCap d) (cachedLoss d z (2*j)) =
      scoreBand (square L) N (errorCap d) w (unpackBlocks m (square L) j)

theorem coversLoss (p : 0 < m) (v : m^(square L) = 2^(d.r-1))
    (e : matchesBand d z m L N w) :
    2^(d.r-1) = extremes errorCap d z +
      (repeatCount (addresses m) 0 (square L)).total
        (fun x => middleBit (scoreBand (square L) N (errorCap d) w x)) := by
  rw [extremes,farSum,unpackAverage p,v,← addSums]
  have t : sumFirst (fun _ => 1) (2^(d.r-1)) = 2^(d.r-1) := (addConst 1 _).trans (Nat.mul_one _)
  apply Eq.trans t.symm
  apply sumCongr
  intro j hj
  dsimp only
  rw [Nat.zero_add,← e j hj,nearFar]

theorem concreteBlocks {p : Chance} (a : 0 < m) (v : m^(square L) = 2^(d.r-1))
    (e : matchesBand d z m L N w)
    (l : 0 < L) (s : markScale p*(H*2)*8 ≤ L)
    (h : ∀ i, i < square L → spread (addresses m) (w i) (errorCap d + errorCap d) H) :
    BlockCertificate p d z (addresses m) 0 L H N w := by
  refine ⟨addressSwap m,?_,l,s,h,?_,Nat.le_of_eq (coversLoss a v e)⟩
  · rw [addressCount]; exact a
  · rw [repeatCard,addressCount,v]
#print axioms coversLoss
#print axioms concreteBlocks
end SatReview.Gen.Hist

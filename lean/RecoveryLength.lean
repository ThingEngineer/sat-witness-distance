import AffineSize
namespace SatReview.Gen.Hist.Iso
open Names
open Walsh
theorem equalScale {e : Nat} (q : Chance) (g h : CNF (e+1)) (d L : Nat)
    (z : g.length = h.length) :
    votingScale q (instanceFor g d L) = votingScale q (instanceFor h d L) := by
  have l : (instanceFor g d L).source.length = (instanceFor h d L).source.length :=
    (sourceSize g).trans (z.trans (sourceSize h).symm)
  rw [votingScale,votingScale,l]
  rfl

theorem equalCoins (q : Chance) (m : Program) (n : Nat) (g h : CNF n)
    (z : g.length = h.length) : uniformCoins q m n g = uniformCoins q m n h := by
  cases n with
  | zero => rfl
  | succ n =>
    unfold uniformCoins
    dsimp only
    unfold recoveryCoins coinBudget
    rw [z,equalScale q g h _ _ z]
    rfl

variable {n : Nat}
def freshBits (q : Chance) (m : Program) (g : CNF n) (j : Nat) :=
  uniformCoins q m (vars n j) (encode g j [])

theorem exactCoins (q : Chance) (m : Program) (g : CNF n) (j : Nat) (a : Bits) :
    uniformCoins q m (vars n j) (encode g j a) = freshBits q m g j :=
  equalCoins _ _ _ _ _ ((encodeSize g j a).trans (encodeSize g j []).symm)

theorem freshBound (q : Chance) (m : Program) (g : CNF n) (j : Nat) :
    PolyAt (sourceCap q (vars n j) (clauses n g.length j)) (stageFactor q m)
      (1+stagePower m) (freshBits q m g j) := by
  rw [← encodeSize g j []]
  exact coinBound q m _ _
#print axioms equalScale
#print axioms equalCoins
#print axioms exactCoins
#print axioms freshBound
end SatReview.Gen.Hist.Iso

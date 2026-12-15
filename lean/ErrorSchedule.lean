import AddressRecovery
namespace SatReview.Gen.Hist.Walsh
open Names
-- A polynomial dimension independent of both the answer and the current history.
def scaleFor (n m : Nat) := (n+2)+m
def limitFor (q : Chance) (n : Nat) := n*(roundsFactor q + roundsFactor q)

def required (q : Chance) (n m : Nat) :=
  16 * (1260 * (limitFor q n * triples (scaleFor n m)))

def sideLength (q : Chance) := markScale q*(72*2)*8

theorem sidePositive (q : Chance) : 0 < sideLength q :=
  Nat.mul_pos (Nat.mul_pos (markPos q) (by decide)) (by decide)

theorem stageError {q : Chance} {e d L : Nat} {g : CNF (e+1)} {t : HistoryState}
    (fit : addressBits d L ≤ e+1) (small : shrinking q (instanceFor g d L) t) :
    16 * errorCap (atStage (instanceFor g d L) t) ≤ required q (e+1) g.length := by
  let base := instanceFor g d L
  let S := scaleFor (e+1) g.length
  have w : (atStage base t).w ≤ S := Nat.le_add_right ((e+1)+2) g.length
  have m : (atStage base t).source.length ≤ S :=
    Nat.le_trans (Nat.le_of_eq (sourceSize g)) (Nat.le_add_left _ _)
  have r : base.r ≤ S := Nat.le_trans (Nat.le_of_eq (packedBits g d L))
    (Nat.le_trans fit (Nat.le_trans (Nat.le_add_right (e+1) 2) w))
  have a := budgetWithTreeAllowance (atStage base t) S w m r
  have b : t.fst.length+1 ≤ limitFor q (e+1) := mapsFit small
  exact Nat.mul_le_mul_left 16 (Nat.le_trans a
    (Nat.mul_le_mul_left 1260 (Nat.mul_le_mul_right (triples S) b)))

theorem scheduleFits {q : Chance} {e d L : Nat} {g : CNF (e+1)}
    (large : required q (e+1) g.length ≤ d) (fit : addressBits d L ≤ e+1) :
    errorFits q g d L :=
  fun _ h _ => Nat.le_trans (stageError fit h) large
#print axioms sidePositive
#print axioms stageError
#print axioms scheduleFits
end SatReview.Gen.Hist.Walsh

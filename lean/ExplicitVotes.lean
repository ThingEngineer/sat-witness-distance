import TableWidth
namespace SatReview.Gen.Hist.Walsh
open Names
def explicitAxis (d : Nat) := axis (addressWidth d) d

theorem explicitMoments (d : Nat) :
    completeAxis (explicitAxis d) ∧ bitsUsed (explicitAxis d) = addressWidth d ∧
    tensorWidth (explicitAxis d) = d ∧ independentAxis (explicitAxis d) ∧
    voteMoments (explicitAxis d) (explicitAxis d) := by
  have q := tableFacts (addressWidth d) d
  exact ⟨q.left,q.right.left,q.right.right,singleAxis (tableIndependent (widthRoom d)),
    tableMoments (widthRoom d)⟩

theorem explicitPeriod (d : Nat) : periodXY (explicitAxis d) (explicitAxis d) <
    square (4*triples (d+1)) := by
  rw [periodXY,(explicitMoments d).right.left]
  have h := widthCost d
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h (powPos _))
    (Nat.mul_le_mul_right _ (Nat.le_of_lt h))

theorem slackSquare (e : Nat) : 4*square (four (e+e)) = square (16*e) := by
  rw [fourMul,← twiceN,← Rank.reassoc 4 2]
  have h := sqScale 2 ((4*2)*e)
  rw [← Rank.reassoc 2] at h
  exact h.symm

def instanceFor {e : Nat} (g : CNF (e+1)) (d L : Nat) :=
  packedInput g (explicitAxis d) (explicitAxis d) (square L)

def errorFits {e : Nat} (q : Chance) (g : CNF (e+1)) (d L : Nat) :=
  let base := instanceFor g d L
  ∀ t, shrinking q base t → threshold base ≤ t.snd →
    16 * errorCap (atStage base t) ≤ d

theorem explicitRoom {e d L : Nat} {q : Chance} {g : CNF (e+1)}
    (p : 0 < d) (r : errorFits q g d L) :
    fitsErrors q g (explicitAxis d) (explicitAxis d) L := by
  intro t h b
  unfold roomForError
  rw [(explicitMoments d).right.right.left,slackSquare]
  exact ⟨Nat.mul_pos p p,squareLe (r t h b)⟩

theorem explicitRecovery {q : Chance} (h : Randomized (uniqueOn restricted3) q) :
    ∃ m, uniqueCorrect m q ∧ ∀ e (g : CNF (e+1)) d L,
      let base := instanceFor g d L
      (∀ b v, votedWitness q m base g b = some v → Sat g v) ∧
      (Width g → 0 < d → 0 < L → markScale q*(72*2)*8 ≤ L →
        (addressWidth d + addressWidth d)*square L + 1 ≤ e+1 → errorFits q g d L →
        (∀ b : Bits, b.length = coinBudget q m base →
          let t := lastVote q (stageAllowance q m (votingScale q base)) m base b
          t.snd < threshold base ∧ t.fst.length < stageCap q base) ∧
        (Unique g → AtLeast 15 16 (coinBudget q m base)
          (fun b => ∃ v, votedWitness q m base g b = some v))) := by
  cases generatedRecovery h with
  | intro m hm =>
    refine ⟨m,hm.left,?_⟩
    intro n f d L base
    have z := explicitMoments d
    have w := hm.right n f (explicitAxis d) (explicitAxis d) L
    refine ⟨w.left,?_⟩
    intro gWidth dp lp size fit err
    have u : packedLength (explicitAxis d) (explicitAxis d) (square L) ≤ n+1 := by
      rw [packedLength,z.right.left]
      exact fit
    exact w.right gWidth z.left z.left lp size u z.right.right.right.right
      (explicitRoom dp err)
#print axioms explicitMoments
#print axioms explicitPeriod
#print axioms slackSquare
#print axioms explicitRoom
#print axioms explicitRecovery
end SatReview.Gen.Hist.Walsh

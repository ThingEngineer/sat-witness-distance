import SchedulePhysical
namespace SatReview.Gen.Hist.VM.Schedule
open Names Iso Aff Selector
-- All active prefixes fit, without assuming an approximation guarantee.
def blockWidthFor (q : Chance) (m : Program) (d : Input) :=
  stageAllowance q m (votingScale q d)

theorem validBase {n : Nat} (g : CNF (n+1)) (q : Chance) (m : Program) (l : fitsAddress q g) :
    let d := instanceAt q g
    LayoutOK d ∧ stagesFit q (blockWidthFor q m d) m d ∧
      budgeted q d (stageCap q d) (startStage d) := by
  let D := Walsh.dimension (n+1) g.length
  let L := Walsh.sideLength q
  have v := Walsh.explicitMoments D
  have f : packedLength (Walsh.explicitAxis D) (Walsh.explicitAxis D) (square L) ≤ n+1 := by
    rw [packedLength,v.right.left]
    exact l
  have w := generatedSchedule (q:=q) (g:=g) v.left v.left (Walsh.sidePositive q)
    (Nat.le_refl _) f v.right.right.right.right
    (Walsh.explicitRoom (Walsh.dimensionPositive _ _) (Walsh.automaticError l))
  refine ⟨w.packing.layout,allAllowances (fitsScale _ _) _ (packedMass w),?_,?_⟩
  · exact Descent.nil _
  · intro _
    exact Nat.zero_add _

theorem prefixBudget {q : Chance} {m : Program} {d : Input} {t : Nat}
    (o : LayoutOK d) (fit : stagesFit q t m d) (i j : Nat) (x : HistoryState)
    (h : budgeted q d (i+j) x) (b : Bits) (e : i*t ≤ b.length) :
    budgeted q d j (finishState t (chooseNext q m d) i x b) := by
  induction i generalizing x b with
  | zero => rw [Nat.zero_add] at h; exact h
  | succ i ih =>
    rw [Nat.succ_add] at h
    rw [Nat.succ_mul,Nat.add_comm] at e
    have v := (splitTape t b (Nat.le_trans (Nat.le_add_right _ _) e)).left
    rw [finishState]
    apply ih _ _ _ (dropRoom _ _ _ e)
    cases Nat.lt_or_ge x.snd (threshold d) with
    | inl l =>
      rw [chooseNext,if_neg (Nat.not_le_of_gt l)]
      exact ⟨h.left,fun a => False.elim (Nat.not_le_of_gt l a)⟩
    | inr ask =>
      have u := fit x h.left ask
      have r := Nat.le_trans u.right (Nat.le_of_eq v.symm)
      exact advanceBudget h ask (votePace (stageLayout o x) ask (stageCapPos _ _) u.left r)
#print axioms validBase
#print axioms prefixBudget
end SatReview.Gen.Hist.VM.Schedule

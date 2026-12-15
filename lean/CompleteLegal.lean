import CompleteStage
namespace SatReview.Gen.Hist.VM.Complete
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
theorem prefixLegal {q : Chance} {m : Program} {d : Input} {t : Nat} {g : CNF d.n}
    (o : LayoutOK d) (fit : stagesFit q t m d) (i j : Nat) (x : HistoryState)
    (h : budgeted q d (i+j) x) (u : Legal (atStage d x) g) (b : Bits) (e : i*t ≤ b.length) :
    Legal (atStage d (finishState t (chooseNext q m d) i x b)) g := by
  induction i generalizing x b with
  | zero => exact u
  | succ i ih =>
    rw [Nat.succ_add] at h
    rw [Nat.succ_mul,Nat.add_comm] at e
    have v := (splitTape t b (Nat.le_trans (Nat.le_add_right _ _) e)).left
    rw [finishState]
    apply ih _ _ _ _ (dropRoom _ _ _ e)
    · exact prefixBudget o fit 1 (i+j) x (by rw [Nat.add_comm]; exact h) b
        (by rw [Nat.one_mul]; exact Nat.le_trans (Nat.le_add_right _ _) e)
    cases Nat.lt_or_ge x.snd (threshold d) with
    | inl l => rw [chooseNext,if_neg (Nat.not_le_of_gt l)]; exact u
    | inr ask =>
      have w := fit x h.left ask
      have r := Nat.le_trans w.right (Nat.le_of_eq v.symm)
      have p := votePace (stageLayout o x) ask (stageCapPos _ _) w.left r
      rw [chooseNext,if_pos ask]
      exact nextLegal u p.step
theorem initialLegal {n : Nat} (g : CNF (n+1)) (q : Chance) (w : Width g)
    (l : fitsAddress q g) : Legal (instanceAt q g) g := by
  let D := Walsh.dimension (n+1) g.length
  let L := Walsh.sideLength q
  have f : packedLength (Walsh.explicitAxis D) (Walsh.explicitAxis D) (square L) ≤ n+1 := by
    rw [packedLength,(Walsh.explicitMoments D).right.left]
    exact l
  exact packedLegal w f
#print axioms prefixLegal
#print axioms initialLegal
end SatReview.Gen.Hist.VM.Complete

import RandomLoop
namespace SatReview.Gen.Hist
open Names
variable {p : Chance} {m : Program} {base : Input} {g : CNF base.n} {t j : Nat}
theorem liveStep (o : LayoutOK base) (u : Unique g) (ok : uniqueCorrect m p)
    (fit : stagesFit p t m base) (x : HistoryState) (h : liveRank p base g (j+1) x) :
    ∃ mark : Bits → Bool,
      (16*stageCap p base)*coinTotal t (fun b => bit (mark b)) ≤ tapes t ∧
      ∀ b : Bits, b.length = t → mark b = false → liveRank p base g j (chooseNext p m base x b) := by
  cases Nat.lt_or_ge x.snd (threshold base) with
  | inl small =>
    refine ⟨fun _ => false,?_,?_⟩
    · rw [coinConst t (bit false),show bit false = 0 from rfl,Nat.zero_mul,Nat.mul_zero]; exact Nat.zero_le _
    · intro b _ _
      rw [chooseNext,if_neg (Nat.not_le_of_gt small)]
      exact ⟨⟨h.bound.left,fun q => False.elim (Nat.not_le_of_gt small q)⟩,h.legal,h.existsWord⟩
  | inr ask =>
    let d := atStage base x
    let A := stageCap p base
    have s := fit x h.bound.left ask
    have a := stageCapPos p base
    have layout := stageLayout o x
    cases liveCall h.legal layout u h.existsWord ok with
    | intro v w =>
      have r := stageRisk (f := coinMarks m d (residueOf d v)) p a w.right.left
        (fun b _ E => w.right.right b E)
      refine ⟨fun b => vote p A m d b (residueOf d v),padRisk s.right _ r,?_⟩
      intro b len safe
      have l := Nat.le_trans s.right (Nat.le_of_eq len.symm)
      have pace := votePace (b := b) layout ask a s.left l
      refine ⟨advanceBudget h.bound ask pace,?_,?_⟩
      · rw [chooseNext,if_pos ask]
        exact nextLegal h.legal pace.step
      · rw [chooseNext,if_pos ask]
        exact voteSurvives h.legal layout w.left pace safe

theorem recoverUnique (o : LayoutOK base) (l : Legal base g)
    (z : base.maps = []) (u : Unique g) (ok : uniqueCorrect m p)
    (fit : stagesFit p t m base) :
    AtLeast 15 16 (stageCap p base*t) (fun b => runVoting p t m base g b = true) := by
  have h : Has g := by
    cases u with
    | intro v a => exact ⟨v,a.left⟩
  apply riskToSuccess (stageCapPos p base)
  exact firstLoss (chooseNext p m base) (confirm base g) (liveRank p base g)
    (fun _ => rankFinish o) (fun _ => liveStep o u ok fit)
    _ _ (rankStart p l o z h)

theorem confirmSound (x : HistoryState) (h : confirm base g x = true) : Has g := by
  unfold confirm at h
  cases e : scan g base.r x.fst x.snd with
  | none => rw [e] at h; cases h
  | some k => exact ⟨_,(scanSound g _ _ _ k e).right⟩

theorem votingSound (p : Chance) (t : Nat) (m : Program) (b : Bits)
    (h : runVoting p t m base g b = true) : Has g := by
  have go (j : Nat) (x : HistoryState) (c : Bits)
      (a : adaptive t (chooseNext p m base) (confirm base g) j x c = true) : Has g := by
    induction j generalizing x c with
    | zero => exact confirmSound _ a
    | succ j ih =>
      rw [adaptive] at a
      exact ih _ _ a
  exact go _ _ _ h
#print axioms liveStep
#print axioms recoverUnique
#print axioms confirmSound
#print axioms votingSound
end SatReview.Gen.Hist

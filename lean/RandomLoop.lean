import VotingStep
namespace SatReview.Gen.Hist
open Names
variable {p : Chance} {m : Program} {base : Input} {g : CNF base.n}
def stageCap (p : Chance) (base : Input) := cap (roundsFactor p) base

theorem scalePos (p : Chance) : 0 < roundsFactor p :=
  Nat.lt_of_lt_of_le (by decide) (factorTwo p)

theorem stageCapPos (p : Chance) (base : Input) : 0 < stageCap p base :=
  Nat.mul_pos (Nat.zero_lt_succ _) (Nat.lt_of_lt_of_le (scalePos p) (Nat.le_add_right _ _))

abbrev HistoryState := List MapData × Nat

def atStage (base : Input) (x : HistoryState) := {base with maps := x.fst, limit := x.snd}
def startStage (base : Input) : HistoryState := (base.maps,base.limit)

def chooseNext (p : Chance) (m : Program) (base : Input) (x : HistoryState) (b : Bits) : HistoryState :=
  if threshold base ≤ x.snd then
    let y := voted p (stageCap p base) m (atStage base x) b
    (y.fst :: x.fst,y.snd)
  else x

def confirm (base : Input) (g : CNF base.n) (x : HistoryState) : Bool :=
  (scan g base.r x.fst x.snd).isSome

def runVoting (p : Chance) (t : Nat) (m : Program) (base : Input) (g : CNF base.n) :=
  adaptive t (chooseNext p m base) (confirm base g) (stageCap p base) (startStage base)

def shrinking (p : Chance) (base : Input) (x : HistoryState) :=
  Descent (roundsFactor p + roundsFactor p) x.fst.length (2^base.n) x.snd

def budgeted (p : Chance) (base : Input) (j : Nat) (x : HistoryState) :=
  shrinking p base x ∧
    (threshold base ≤ x.snd → x.fst.length+j = stageCap p base)

structure liveRank (p : Chance) (base : Input) (g : CNF base.n) (j : Nat) (x : HistoryState) : Prop where
  bound : budgeted p base j x
  legal : Legal (atStage base x) g
  existsWord : Has (formula (atStage base x))

def stagesFit (p : Chance) (t : Nat) (m : Program) (base : Input) :=
  ∀ x, shrinking p base x → threshold base ≤ x.snd →
    markMass p (atStage base x) ∧ stageBits p (stageCap p base) m (atStage base x) ≤ t

theorem advanceBudget {x : HistoryState} {j : Nat} {b : Bits}
    (h : budgeted p base (j+1) x)
    (ask : threshold base ≤ x.snd)
    (speed : let y := voted p (stageCap p base) m (atStage base x) b
             Pace (roundsFactor p) base.r y.fst y.snd x.snd) :
    budgeted p base j (chooseNext p m base x b) := by
  rw [chooseNext,if_pos ask]
  refine ⟨addRound h.left (budgetDrop speed) (twoLeft speed),?_⟩
  intro _
  dsimp only
  rw [List.length_cons,Nat.succ_add]
  exact h.right ask

theorem belowStop {x : HistoryState} (h : budgeted p base 0 x) :
    x.snd < threshold base := by
  cases Nat.lt_or_ge x.snd (threshold base) with
  | inl l => exact l
  | inr l =>
    have v := callCap (Nat.lt_of_lt_of_le (scalePos p) (Nat.le_add_right _ _))
      base.n h.left (twoInitial base)
    exact False.elim (Nat.ne_of_lt v (h.right l))

theorem stageLayout (o : LayoutOK base) (x : HistoryState) :
    LayoutOK (atStage base x) := ⟨o.axis,o.pos,o.fits⟩

theorem rankStart (p : Chance) (l : Legal base g) (o : LayoutOK base)
    (z : base.maps = []) (h : Has g) :
    liveRank p base g (stageCap p base) (startStage base) := by
  refine ⟨⟨?_,?_⟩,l,(initialQuery l o.axis z).mpr h⟩
  · unfold shrinking startStage
    dsimp only
    rw [startSize l z,z]
    exact Descent.nil _
  · intro _
    unfold startStage
    dsimp only
    rw [z,List.length_nil,Nat.zero_add]

theorem rankFinish (o : LayoutOK base) {x : HistoryState} (h : liveRank p base g 0 x) :
    confirm base g x = true := by
  have w := (hasGood h.legal o.axis).mp h.existsWord
  cases scanComplete g base.r x.fst x.snd w with
  | intro i e => rw [confirm,e]; rfl
#print axioms scalePos
#print axioms stageCapPos
#print axioms advanceBudget
#print axioms belowStop
#print axioms stageLayout
#print axioms rankStart
#print axioms rankFinish
end SatReview.Gen.Hist

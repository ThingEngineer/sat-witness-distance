import VoteRecovery
namespace SatReview.Gen.Hist
open Names
variable {p : Chance} {m : Program} {base : Input} {g : CNF base.n} {t j : Nat}

def finishState (t : Nat) (next : HistoryState → Bits → HistoryState) :
    Nat → HistoryState → Bits → HistoryState
  | 0, x, _ => x
  | n+1, x, b => finishState t next n (next x (b.take t)) (b.drop t)

theorem finishEq (t : Nat) (next : HistoryState → Bits → HistoryState)
    (endTest : HistoryState → Bool) (n : Nat) (x : HistoryState) (b : Bits) :
    adaptive t next endTest n x b = endTest (finishState t next n x b) := by
  induction n generalizing x b with
  | zero => rfl
  | succ n ih => rw [adaptive,finishState,ih]

theorem splitBits (b : Bits) (t n : Nat) (e : b.length = t+n) :
    (b.take t).length = t ∧ (b.drop t).length = n := by
  induction t generalizing b with
  | zero => rw [Nat.zero_add] at e; exact ⟨rfl,e⟩
  | succ t ih =>
    cases b with
    | nil => rw [Nat.succ_add] at e; cases e
    | cons x b =>
      rw [List.length_cons,Nat.succ_add] at e
      have v := ih b (Nat.succ.inj e)
      exact ⟨congrArg Nat.succ v.left,v.right⟩

theorem finalBudget (o : LayoutOK base) (fit : stagesFit p t m base)
    (x : HistoryState) (h : budgeted p base j x) (b : Bits) (e : b.length = j*t) :
    budgeted p base 0 (finishState t (chooseNext p m base) j x b) := by
  induction j generalizing x b with
  | zero => exact h
  | succ j ih =>
    rw [Nat.succ_mul,Nat.add_comm (j*t)] at e
    have len := splitBits _ _ _ e
    rw [finishState]
    apply ih _ _ _ len.right
    cases Nat.lt_or_ge x.snd (threshold base) with
    | inl l =>
      rw [chooseNext,if_neg (Nat.not_le_of_gt l)]
      exact ⟨h.left,fun a => False.elim (Nat.not_le_of_gt l a)⟩
    | inr ask =>
      have u := fit x h.left ask
      have r := Nat.le_trans u.right (Nat.le_of_eq len.left.symm)
      exact advanceBudget h ask (votePace (stageLayout o x) ask (stageCapPos _ _) u.left r)

def lastVote (p : Chance) (t : Nat) (m : Program) (base : Input) :=
  finishState t (chooseNext p m base) (stageCap p base) (startStage base)

theorem votingStops (o : LayoutOK base) (l : Legal base g) (z : base.maps = [])
    (fit : stagesFit p t m base) (b : Bits) (e : b.length = stageCap p base*t) :
    (lastVote p t m base b).snd < threshold base ∧
    (lastVote p t m base b).fst.length < stageCap p base := by
  have h : budgeted p base (stageCap p base) (startStage base) := by
    constructor
    · unfold shrinking startStage
      dsimp only
      rw [startSize l z,z]
      exact Descent.nil _
    · intro _
      unfold startStage
      dsimp only
      rw [z,List.length_nil,Nat.zero_add]
  have v := finalBudget o fit _ h b e
  exact ⟨belowStop v,callCap (Nat.lt_of_lt_of_le (scalePos p) (Nat.le_add_right _ _))
    base.n v.left (twoInitial base)⟩

def voteWitness (p : Chance) (t : Nat) (m : Program) (base : Input) (g : CNF base.n) (b : Bits) :=
  extract (atStage base (lastVote p t m base b)) g

theorem voteWitnessEq (b : Bits) :
    runVoting p t m base g b = true ↔ ∃ w, voteWitness p t m base g b = some w := by
  rw [runVoting,finishEq]
  let x := lastVote p t m base b
  have e : confirm base g x = true ↔ ∃ w, extract (atStage base x) g = some w := by
    unfold confirm extract atStage
    dsimp only
    cases scan g base.r x.fst x.snd with
    | none =>
      constructor
      · intro a; cases a
      · intro a; cases a with
        | intro _ h => cases h
    | some i => exact ⟨fun _ => ⟨_,rfl⟩,fun _ => rfl⟩
  exact e

theorem witnessChecked (b : Bits) (v : Word base.n)
    (h : voteWitness p t m base g b = some v) : Sat g v := by
  unfold voteWitness extract at h
  let x := atStage base (lastVote p t m base b)
  cases e : scan g x.r x.maps x.limit with
  | none => rw [e] at h; cases h
  | some i =>
    rw [e] at h
    cases h
    exact (scanSound g _ _ _ i e).right
#print axioms finishEq
#print axioms splitBits
#print axioms finalBudget
#print axioms votingStops
#print axioms voteWitnessEq
#print axioms witnessChecked
end SatReview.Gen.Hist

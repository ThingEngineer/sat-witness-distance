import VoteScale
namespace SatReview.Gen.Hist
open Names
variable {p : Chance} {base : Input} {D : Nat} {g : CNF base.n}

def stageFactor (p : Chance) (m : Program) :=
  (16*square (markScale p)) * (m.clock.factor*packetFactor^m.clock.power)

def stagePower (m : Program) := 1 + 28*m.clock.power
def stageAllowance (p : Chance) (m : Program) (D : Nat) :=
  stageFactor p m * D^stagePower m

def perWordMass (p : Chance) (base : Input) :=
  ∀ x, shrinking p base x → threshold base ≤ x.snd → markMass p (atStage base x)

theorem tapeAllowance (s : VotingScale p base D) (m : Program) (x : HistoryState)
    (a : shrinking p base x) :
    stageBits p (stageCap p base) m (atStage base x) ≤ stageAllowance p m D := by
  have z := atFactor m.clock.factor (powersAt (votePacket s a) m.clock.power)
  have u := atTimes (atFactor 16 (atUnit s.stages))
    (atConst (Nat.lt_of_lt_of_le (powPos _) s.period) (square (markScale p)) 0)
  exact atTimes u z

theorem allAllowances (s : VotingScale p base D) (m : Program) (h : perWordMass p base) :
    stagesFit p (stageAllowance p m D) m base :=
  fun x a e => ⟨h x a e,tapeAllowance s m x a⟩

def coinBudget (p : Chance) (m : Program) (base : Input) :=
  stageCap p base * stageAllowance p m (votingScale p base)

theorem totalCoins (p : Chance) (m : Program) (base : Input) :
    PolyAt (votingScale p base) (stageFactor p m) (1 + stagePower m) (coinBudget p m base) := by
  have t : PolyAt (votingScale p base) (stageFactor p m) (stagePower m)
      (stageAllowance p m (votingScale p base)) := Nat.le_refl _
  have e := atTimes (atUnit (fitsScale p base).stages) t
  rw [Nat.one_mul] at e
  exact e

def votedWitness (p : Chance) (m : Program) (base : Input) (g : CNF base.n) :=
  voteWitness p (stageAllowance p m (votingScale p base)) m base g

theorem massRecovery (a : Randomized (uniqueOn restricted3) p) :
    ∃ m, uniqueCorrect m p ∧ ∀ base (g : CNF base.n),
      (∀ b v, votedWitness p m base g b = some v → Sat g v) ∧
      (LayoutOK base → Legal base g → base.maps = [] → perWordMass p base →
        (∀ b : Bits, b.length = coinBudget p m base →
          let x := lastVote p (stageAllowance p m (votingScale p base)) m base b
          x.snd < threshold base ∧ x.fst.length < stageCap p base) ∧
        (Unique g → AtLeast 15 16 (coinBudget p m base)
          (fun b => ∃ v, votedWitness p m base g b = some v))) := by
  cases a with
  | intro m ok =>
    refine ⟨m,ok,?_⟩
    intro base g
    refine ⟨fun b v => witnessChecked b v,?_⟩
    intro o l z h
    have f := allAllowances (fitsScale p base) m h
    exact ⟨votingStops o l z f,fun u => uniqueRecovery o l z u ok f⟩
#print axioms tapeAllowance
#print axioms allAllowances
#print axioms totalCoins
#print axioms massRecovery
end SatReview.Gen.Hist

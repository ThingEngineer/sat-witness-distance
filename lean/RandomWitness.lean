import VotingBudget
namespace SatReview.Gen.Hist
open Names
variable {p : Chance} {m : Program} {base : Input} {g : CNF base.n} {t : Nat}

theorem uniqueRecovery (o : LayoutOK base) (l : Legal base g)
    (z : base.maps = []) (u : Unique g) (ok : uniqueCorrect m p)
    (fit : stagesFit p t m base) :
    AtLeast 15 16 (stageCap p base*t) (fun b => ∃ v, voteWitness p t m base g b = some v) :=
  probabilityTransfer _ _ _ _ _ (fun b _ => voteWitnessEq b) (recoverUnique o l z u ok fit)

theorem fromRandomUnique (a : Randomized (uniqueOn restricted3) p) :
    ∃ m, uniqueCorrect m p ∧
      ∀ base (g : CNF base.n), LayoutOK base → Legal base g → base.maps = [] →
      ∀ t, stagesFit p t m base →
        (∀ b : Bits, b.length = stageCap p base*t →
          (lastVote p t m base b).snd < threshold base ∧
          (lastVote p t m base b).fst.length < stageCap p base) ∧
        (∀ b v, voteWitness p t m base g b = some v → Sat g v) ∧
        (Unique g → AtLeast 15 16 (stageCap p base*t)
          (fun b => ∃ v, voteWitness p t m base g b = some v)) := by
  cases a with
  | intro m h =>
    refine ⟨m,h,?_⟩
    intro base g o l z t f
    exact ⟨votingStops o l z f,fun b v => witnessChecked b v,fun u => uniqueRecovery o l z u h f⟩
#print axioms uniqueRecovery
#print axioms fromRandomUnique
end SatReview.Gen.Hist

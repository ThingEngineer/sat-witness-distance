import SelectDispatcher
namespace SatReview.Gen.Hist.VM.Selector
open Names Iso Aff
def fitsAddress (q : Chance) {N : Nat} (g : CNF N) :=
  Walsh.addressBits (Walsh.dimension N g.length) (Walsh.sideLength q) ≤ N

def instanceAt (q : Chance) {n : Nat} (g : CNF (n+1)) :=
  Walsh.instanceFor g (Walsh.dimension (n+1) g.length) (Walsh.sideLength q)

theorem directLaw (q : Chance) (m : Program) {n : Nat} (g : CNF (n+1)) (u : ¬ fitsAddress q g) :
    choose (Walsh.sideLength q) (putCNF g []) = false ∧
    Walsh.uniformCoins q m (n+1) g = 0 ∧
    (∀ b, Walsh.uniformWitness q m (n+1) g b = Walsh.direct g) ∧
    2^(n+1) ≤ Walsh.periodCap (Walsh.dimension (n+1) g.length) (Walsh.sideLength q) := by
  refine ⟨(chooseExact _ _).trans (voteNo _ _ _ u),?_,?_,(Walsh.directBound u).right⟩
  · unfold fitsAddress at u
    rw [Walsh.uniformCoins]
    dsimp only
    unfold Walsh.recoveryCoins
    rw [if_neg u]
  · intro b
    unfold fitsAddress at u
    rw [Walsh.uniformWitness]
    dsimp only
    unfold Walsh.recover
    rw [if_neg u]

theorem votingLaw (q : Chance) (m : Program) {n : Nat} (g : CNF (n+1)) (u : fitsAddress q g) :
    choose (Walsh.sideLength q) (putCNF g []) = true ∧
    Walsh.uniformCoins q m (n+1) g = coinBudget q m (instanceAt q g) ∧
    ∀ b, Walsh.uniformWitness q m (n+1) g b = votedWitness q m (instanceAt q g) g b := by
  refine ⟨(chooseExact _ _).trans (voteYes _ _ _ u),?_,?_⟩
  · unfold fitsAddress at u
    rw [Walsh.uniformCoins]
    dsimp only
    unfold Walsh.recoveryCoins
    rw [if_pos u]
    rfl
  · intro b
    unfold fitsAddress at u
    rw [Walsh.uniformWitness]
    dsimp only
    unfold Walsh.recover
    rw [if_pos u]
    rfl
#print axioms directLaw
#print axioms votingLaw
end SatReview.Gen.Hist.VM.Selector

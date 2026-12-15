import SelectSemantics
namespace SatReview.Gen.Hist.VM.Selector
open Names Iso Aff
def DirectAnswers (q : Chance) (F : RecoveryFn) :=
  ∀ x j, j ≤ leading x → ∀ n (g : CNF (n+1)), Width g →
    (putCNF g []).length ≤ packetClock.bound x.length → ¬ fitsAddress q g →
    ∀ z, F x j (putCNF g []) z = asReply z (Walsh.direct g)

def VotingAnswers (q : Chance) (m : Program) (G : RecoveryFn) :=
  ∀ x j, j ≤ leading x → ∀ n (g : CNF (n+1)), Width g →
    (putCNF g []).length ≤ packetClock.bound x.length → fitsAddress q g →
    ∀ b : Bits, b.length = coinBudget q m (instanceAt q g) → ∀ z,
    G x j (putCNF g []) (b++z) = asReply z (votedWitness q m (instanceAt q g) g b)

theorem branchAnswers {q : Chance} {m : Program} {F G : RecoveryFn}
    (a : DirectAnswers q F) (e : VotingAnswers q m G) :
    PacketAnswers q m (pickFn (Walsh.sideLength q) F G) := by
  intro x j l n g pos w t b v z
  cases n with
  | zero => cases pos
  | succ n =>
    unfold pickFn
    cases Nat.lt_or_ge (n+1) (Walsh.addressBits (Walsh.dimension (n+1) g.length)
      (Walsh.sideLength q)) with
    | inl u =>
      have h : ¬ fitsAddress q g := Nat.not_le_of_gt u
      have i := directLaw q m g h
      rw [i.left,i.right.right.left]
      rw [i.right.left] at v
      cases b with
      | nil => exact a x j l n g w t h z
      | cons => cases v
    | inr u =>
      have i := votingLaw q m g u
      rw [i.left,i.right.right]
      exact e x j l n g w t u b (v.trans i.right.left) z

def Branches (q : Chance) (m : Program) :=
  ∃ k D V d e F G,
    BranchRuns (tapeClock q m) (Walsh.sideLength q) false D k d F ∧
    BranchRuns (tapeClock q m) (Walsh.sideLength q) true V k e G ∧
    DirectAnswers q F ∧ VotingAnswers q m G

theorem branchesSuffice {q : Chance} {m : Program} (h : Branches q m) : Decoder q m := by
  cases h with
  | intro k h =>
    cases h with
    | intro D h =>
      cases h with
      | intro V h =>
        cases h with
        | intro d h =>
          cases h with
          | intro e h =>
            cases h with
            | intro F h =>
              cases h with
              | intro G t =>
                exact ⟨_,_,_,_,dispatchRuns t.left t.right.left,
                  branchAnswers t.right.right.left t.right.right.right⟩

theorem selectorRuntime {q : Chance} (h : Randomized (uniqueOn restricted3) q)
    (impl : ∀ m, uniqueCorrect m q → Branches q m) : InRP satLanguage :=
  affineRuntime h (fun m u => branchesSuffice (impl m u))

theorem selectorHardness {q : Chance} (c : Complete satLanguage)
    (impl : ∀ m, uniqueCorrect m q → Branches q m)
    (h : Randomized (uniqueOn restricted3) q) : RPEqNP :=
  affineHardness c (fun m u => branchesSuffice (impl m u)) h
#print axioms branchAnswers
#print axioms branchesSuffice
#print axioms selectorRuntime
#print axioms selectorHardness
end SatReview.Gen.Hist.VM.Selector

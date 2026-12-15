import AffineJoin
namespace SatReview.Gen.Hist.VM.Aff
open Names Iso
-- A single uniform decoder suffices. It need only be correct for positive arity.
def PacketAnswers (q : Chance) (m : Program) (F : RecoveryFn) :=
  ∀ x j, j ≤ leading x → ∀ n (g : CNF n), 0 < n → Width g →
    (putCNF g []).length ≤ packetClock.bound x.length →
    ∀ b : Bits, b.length = Walsh.uniformCoins q m n g → ∀ z,
    F x j (putCNF g []) (b++z) = asReply z (Walsh.uniformWitness q m n g b)

def Decoder (q : Chance) (m : Program) :=
  ∃ C k d F, PacketRuns (tapeClock q m) C k d F ∧ PacketAnswers q m F

theorem nonemptyQuery (n j : Nat) : 0 < vars n (j+1) := by
  rw [variables,Nat.mul_succ]
  exact Nat.lt_of_lt_of_le (Nat.succ_pos n)
    (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_left _ _))

theorem answerStream {q : Chance} {m : Program} {F : RecoveryFn} (h : PacketAnswers q m F) :
    Recovers q m (precompute (clipped F)) := by
  intro n g w j l a u b v z
  have i : leading (putCNF g []) = n := by unfold putCNF; rw [leadingUnary]
  have t : j ≤ leading (putCNF g []) := by rw [i]; exact l
  have e : a.length ≤ lengthFor (putCNF g []) j := by
    unfold lengthFor
    rw [i,← hashLength,u]
    exact Nat.le_refl _
  have r := (queryBounds t e).left
  rw [assembledExact] at r
  have y := h _ _ t _ _ (nonemptyQuery n j) (encodeWidth w (j+1) a) r b
    (by rw [exactCoins]; exact v) z
  unfold precompute clipped
  rw [assembledExact,y,i]
  exact answerExact _ _ _ _ _ _ _

theorem decoderSuffices {q : Chance} {m : Program} (h : Decoder q m) :
    RecoveryImplementation q m := by
  cases h with
  | intro C h =>
    cases h with
    | intro k h =>
      cases h with
      | intro d h =>
        cases h with
        | intro F a => exact ⟨_,_,_,_,joinedRuns (projectRuns a.left),answerStream a.right⟩

theorem affineRuntime {q : Chance} (h : Randomized (uniqueOn restricted3) q)
    (impl : ∀ m, uniqueCorrect m q → Decoder q m) : InRP satLanguage :=
  isolationRuntime h (fun m u => decoderSuffices (impl m u))

theorem affineHardness {q : Chance} (c : Complete satLanguage)
    (impl : ∀ m, uniqueCorrect m q → Decoder q m)
    (h : Randomized (uniqueOn restricted3) q) : RPEqNP :=
  (randomizedCharacterization c).mpr (affineRuntime h impl)
#print axioms nonemptyQuery
#print axioms answerStream
#print axioms decoderSuffices
#print axioms affineRuntime
#print axioms affineHardness
end SatReview.Gen.Hist.VM.Aff

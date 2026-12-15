import BoostSATRepeat
namespace SatReview.Gen.Hist.VM.BoostSAT
open Names Iso
def rp (m : Program) := ∀ x,
  (satLanguage x → AtLeast 1 2 (fuel m x) (accepts m x)) ∧
  (∀ b : Bits, b.length = fuel m x → accepts m x b → satLanguage x)
def attempt (m : Program) (y b : Bits) := (run m y (b.take (fuel m y))).fst
def judge (m : Program) (u k : Nat) : SelfReduce.Judge :=
  fun y => BoostSAT.any u (attempt m y) k

theorem half (u : Nat) (f : Event) (h : AtLeast 1 2 u (fun b => f b = true)) :
    2*failures u f ≤ tapes u := by
  cases h with
  | intro j e =>
    have l := e.right
    rw [Nat.one_mul,tallyUnique _ _ _ _ e.left (tallyBits f u),← totalTapes u f,twiceN] at l
    have v := Hist.plusCancel l
    rw [← totalTapes u f,twiceN]
    exact Nat.add_le_add_right v _

theorem reliable (m : Program) (h : rp m) (S k : Nat) :
    let u := m.clock.bound S
    SelfReduce.Reliable (judge m u k) S (k*u) (2^k) := by
  let u := m.clock.bound S
  constructor
  · intro y l b e z
    cases hit u (attempt m y) k b e z with
    | intro a p =>
      have v : fuel m y ≤ a.length := Nat.le_trans (monotoneClock m.clock l) (Nat.le_of_eq p.left.symm)
      cases Nat.le.dest v with
      | intro j d =>
        exact (h y).right _ (SelfReduce.divide _ _ _ d.symm).left p.right
  intro y l z
  apply amplify
  exact padRisk (monotoneClock m.clock l) (fun b => !(run m y b).fst)
    (half _ (fun b => (run m y b).fst) ((h y).left z))
#print axioms half
#print axioms reliable
end SatReview.Gen.Hist.VM.BoostSAT

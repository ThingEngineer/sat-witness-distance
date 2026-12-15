import CutsDet
namespace SatReview.Gen.Hist.VM.Cuts
open Names Iso Aff
def probability (k t : Nat) : Ratio := ⟨k,tapes t,by rw [tapeCard]; exact powPos _⟩
def meets (x : Positive) (t : Nat) (E : Bits → Prop) :=
  ∃ k, Tally t E k ∧ ¬x.lower (probability k t)
def success (D : Domain) (x : Positive) :=
  ∃ m : Program, ∀ n g, D n g → Has g →
    meets x (fuel m (putCNF g [])) (fun b => Close Half g (output m (putCNF g []) b n))

theorem atRatio (q : Ratio) (p : 0 < q.num) (t : Nat) (E : Bits → Prop) :
    meets (rational q p) t E ↔ AtLeast q.num q.den t E := by
  constructor
  · intro h
    cases h with
    | intro k a =>
      refine ⟨k,a.left,?_⟩
      rw [Nat.mul_comm q.den]
      cases Nat.lt_or_ge (k*q.den) (q.num*tapes t) with
      | inl e => exact False.elim (a.right e)
      | inr e => exact e
  · intro h
    cases h with
    | intro k a =>
      refine ⟨k,a.left,?_⟩
      have u := a.right
      rw [Nat.mul_comm q.den] at u
      exact fun e => Nat.not_le_of_gt e u

theorem above {x : Positive} (a : x.lower half) (b : below x one) :
    ∃ q : Chance, ∀ D, Randomized D q → success D x := by
  cases b with
  | intro r e =>
    refine ⟨⟨r.num,r.den,(openRight r).mp (separate a e.left),(underOne r).mp e.right⟩,?_⟩
    intro D h
    cases h with
    | intro m w =>
      refine ⟨m,?_⟩
      intro n g u v
      cases w n g u v with
      | intro k z =>
        refine ⟨k,z.left,?_⟩
        intro y
        apply e.left
        apply x.down _ y
        unfold le probability
        dsimp only
        rw [Nat.mul_comm k]
        exact z.right
#print axioms atRatio
#print axioms above
end SatReview.Gen.Hist.VM.Cuts

import EventualFill
namespace SatReview.Gen.Hist.VM.Eventual
open Names Iso Aff
open Cuts
theorem choose {x : Positive} (a : x.lower half) :
    ∃ q : Chance, x.lower ⟨q.num,q.den,Nat.lt_of_le_of_lt (Nat.zero_le _) q.belowOne⟩ := by
  cases x.rounded a with
  | intro r l =>
    cases Nat.lt_or_ge r.num r.den with
    | inl e =>
      exact ⟨⟨r.num,r.den,(openRight r).mp l.left,e⟩,l.right⟩
    | inr e =>
      refine ⟨twoThirds,x.down ?_ l.right⟩
      have z : 2*r.den ≤ r.num*3 := by
        rw [Nat.mul_comm]
        exact Nat.mul_le_mul e (by decide)
      exact z

def Late (D : Domain) (x : Positive) :=
  ∃ (m : Program) (L : Nat), ∀ n g, L ≤ n → D n g → Has g →
    meets x (fuel m (putCNF g [])) (fun b => Close Half g (output m (putCNF g []) b n))

theorem slice {x : Positive} (a : x.lower half) {D : Domain} (h : Late D x) :
    ∃ q, Eventually D q := by
  cases Eventual.choose a with
  | intro q l =>
    cases h with
    | intro m p =>
      cases p with
      | intro L w =>
        refine ⟨q,m,L,?_⟩
        intro n g e u v
        cases w n g e u v with
        | intro k z =>
          have s := separate l z.right
          unfold lt probability at s
          dsimp only at s
          rw [Nat.mul_comm k] at s
          exact ⟨k,z.left,Nat.le_of_lt s⟩
#print axioms choose
#print axioms slice
end SatReview.Gen.Hist.VM.Eventual

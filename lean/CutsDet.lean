import CutsPower
namespace SatReview.Gen.Hist.VM.Cuts
open Names Iso Aff
def frac (e : Exponent) : Ratio :=
  ⟨e.a,e.b,Nat.lt_of_le_of_lt (Nat.zero_le _) e.small⟩
theorem agrees (e : Exponent) (n d : Nat) :
    radius (rational (frac e) e.pos) n d ↔ Beyond e n d :=
  let w := powerRational n (excess n d) (frac e) e.pos
  ⟨fun h => Or.elim h Or.inl (fun p => Or.inr (w.mp p)),
    fun h => Or.elim h Or.inl (fun p => Or.inr (w.mpr p))⟩

theorem roundUp {x : Positive} (h : below x half) :
    ∃ e : Exponent, ∀ n d, radius x n d → Beyond e n d := by
  cases h with
  | intro q a =>
    have z := separate x.positive a.left
    unfold lt zero at z
    dsimp only at z
    rw [Nat.zero_mul,Nat.mul_one] at z
    refine ⟨⟨q.num,q.den,z,(openLeft q).mp a.right⟩,?_⟩
    intro n d w
    cases w with
    | inl k => exact Or.inl k
    | inr k => exact Or.inr (k q a.left)

def Det (D : Domain) :=
  (Deterministic D Half ↔ PEqNP) ∧
  ∀ x : Positive, below x half → (Deterministic D (radius x) ↔ PEqNP)
theorem extendDet {D : Domain} (h : DeterministicTarget D) : Det D := by
  refine ⟨h.left,?_⟩
  intro x a
  constructor
  · intro t
    cases roundUp a with
    | intro e f =>
      apply (h.right e).mp
      cases t with
      | intro m v =>
        refine ⟨m,?_⟩
        intro n g w u
        cases v n g w u with
        | intro y l => exact ⟨y,l.left,f _ _ l.right⟩
  · intro t
    cases h.left.mpr t with
    | intro m v =>
      refine ⟨m,?_⟩
      intro n g w u
      cases v n g w u with
      | intro y l => exact ⟨y,l.left,Or.inl l.right⟩
#print axioms agrees
#print axioms roundUp
#print axioms extendDet
end SatReview.Gen.Hist.VM.Cuts

import Targets
import Ranks
namespace SatReview

-- The natural verifier accepts only the declared width. Mismatched
-- lengths make no accuracy demand. This is a semantic correspondence.
def Natural {n j : Nat} (g : CNF n) (w : Word j) :=
  j = n ∧ Accept g (extend j w)

theorem naturalLength {n j : Nat} (g : CNF n) (z : Word j)
    (h : ∃ w : Word j, Natural g w ∧ Half j (ham z w)) : j = n := by
  cases h with
  | intro w p => exact p.left.left

theorem naturalHalf {n : Nat} (g : CNF n) (z : Word n) :
    (∃ w : Word n, Natural g w ∧ Half n (ham z w)) ↔ Close Half g z := by
  constructor
  · intro h
    cases h with
    | intro w hw => exact ⟨w,hw.left.right,hw.right⟩
  · intro h
    cases h with
    | intro w hw => exact ⟨w,⟨rfl,hw.left⟩,hw.right⟩

-- Failure at most 1/d, written without division or subtraction.
def Risk (d t : Nat) (E : Bits → Prop) :=
  ∃ k f, Tally t E k ∧ k+f = tapes t ∧ d*f ≤ tapes t

def Meets (m : Program) (n : Nat) (g : CNF n) (d : Nat) :=
  Risk d (fuel m (putCNF g [])) (fun b => Close Half g (output m (putCNF g []) b n))

-- One program. The cutoff is uniform over all inputs at a given width.
def High (D : Domain) := ∃ m : Program, ∀ d : Nat, 0 < d → ∃ cutoff : Nat,
  ∀ n g, cutoff ≤ n → D n g → Has g → Meets m n g d
def Exponential (D : Domain) := ∃ m : Program, ∀ n g, D n g → Has g →
  Meets m n g (2^n)
def Eventually (D : Domain) (p : Chance) := ∃ (m : Program) (cutoff : Nat),
  ∀ n g, cutoff ≤ n → D n g → Has g →
    AtLeast p.num p.den (fuel m (putCNF g []))
      (fun b => Close Half g (output m (putCNF g []) b n))

def twoThirds : Chance := ⟨2,3,by decide,by decide⟩
def Question := (Deterministic ordinary3 Half ↔ PEqNP) ∧
                (High ordinary3 ↔ RPEqNP)

theorem powerLower (n : Nat) : n+1 ≤ 2^n := by
  rw [← tapeCard]
  induction n with
  | zero => exact Nat.le_refl 1
  | succ n ih =>
    rw [tapes]
    exact Nat.add_le_add ih (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le n)) ih)

theorem riskMono {d e t : Nat} {E : Bits → Prop} (h : d ≤ e) :
    Risk e t E → Risk d t E := by
  intro w
  cases w with
  | intro k hk =>
    cases hk with
    | intro f p =>
      exact ⟨k,f,p.left,p.right.left,Nat.le_trans (Nat.mul_le_mul_right f h) p.right.right⟩

theorem riskThird (t : Nat) (E : Bits → Prop) : Risk 3 t E → AtLeast 2 3 t E := by
  intro h
  cases h with
  | intro k hk =>
    cases hk with
    | intro f p =>
      refine ⟨k,p.left,?_⟩
      have u := Nat.add_le_add_left p.right.right (3*k)
      rw [← Nat.mul_add, p.right.left, Rank.addProduct 2 1 (tapes t), Nat.one_mul] at u
      cases Nat.lt_or_ge (3*k) (2*tapes t) with
      | inl v => exact False.elim (Nat.not_le_of_gt (Nat.add_lt_add_right v (tapes t)) u)
      | inr v => exact v

theorem exponentialHigh (D : Domain) : Exponential D → High D := by
  intro h
  cases h with
  | intro m hm =>
    refine ⟨m,?_⟩
    intro d _
    refine ⟨d,?_⟩
    intro n g hd dom sat
    have e := Nat.le_trans hd (Nat.le_trans (Nat.le_add_right n 1) (powerLower n))
    exact riskMono e (hm n g dom sat)

theorem highEventually (D : Domain) : High D → Eventually D twoThirds := by
  intro h
  cases h with
  | intro m hm =>
    cases hm 3 (by decide) with
    | intro k hk =>
      exact ⟨m,k,fun n g hn d s => riskThird _ _ (hk n g hn d s)⟩

-- Both extra hypotheses concern actual programs, not a change of quantifiers.
theorem questionConditional (core : CoreReductions)
    (patchSmall : Eventually ordinary3 twoThirds → Randomized ordinary3 twoThirds)
    (amplify : RPEqNP → Exponential ordinary3) : Question := by
  have d := coreEquivalence.mpr core
  exact ⟨d.left.left, ⟨fun hp => (d.right.right.left twoThirds).left.mp
    (patchSmall (highEventually ordinary3 hp)),
    fun h => exponentialHigh ordinary3 (amplify h)⟩⟩

#print axioms naturalLength
#print axioms naturalHalf
#print axioms powerLower
#print axioms riskMono
#print axioms riskThird
#print axioms exponentialHigh
#print axioms highEventually
#print axioms questionConditional
end SatReview

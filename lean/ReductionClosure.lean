import ReductionCost
namespace SatReview.Gen.Hist.VM
open Names
def connect (P Q : Listing) := P.map (relocate 0) ++ Q.map (relocate P.length)

variable {L K : Language} {P : Listing} {k : Nat} {d : Clock} {F : Bits → Bits}

theorem composedRun (h : Converts P k d F) (Q : Listing) (c : Clock) (x : Bits)
    {t : Nat} {f : Event}
    (a : ∀ r, Solves Q (counting 0 (F x) 0 r) (randomTime c (F x).length) t f) :
    Solves (connect P Q) (initial k x) ((reductionBudget d c).clock.bound x.length) t f := by
  have l := placed (connect P Q)
  unfold connect at l
  have u := placedParts l
  have b := u.right
  rw [mapLen,Nat.zero_add] at b
  cases h x with
  | intro r v =>
    have z := shiftRoute (p:=0) u.left v
    have y := shiftSolves (p:=P.length) b (a r)
    unfold moved counting at z
    dsimp only at z
    rw [Nat.zero_add P.length] at z
    exact (Solves.lead z y).weaken (composedTime h c x)

theorem convertP (h : Converts P k d F) (m : Program) :
    ∃ M, ∀ x, accepts M x [] ↔ accepts m (F x) [] := by
  refine ⟨machine (connect P (deterministicCode m)) k (reductionBudget d m.clock).clock,?_⟩
  intro x
  have a := composedRun h _ m.clock x (deterministicGuest m (F x))
  have e := deterministicRun (reductionBudget d m.clock).clock (Nat.le_refl _) a []
  unfold accepts
  rw [e]
  exact Iff.rfl

theorem convertRP (h : Converts P k d F) (v : ∀ x, L x ↔ K (F x)) (m : Program)
    (a : ∀ y, (K y → AtLeast 1 2 (fuel m y) (accepts m y)) ∧
      (∀ b : Bits, b.length = fuel m y → accepts m y b → K y)) : InRP L := by
  apply compiledRP (connect P (randomCode m)) k (reductionBudget d m.clock).clock
  intro x
  exact ⟨_,_,composedRun h _ m.clock x (randomGuest m (F x)),
    fun l => (a _).left ((v x).mp l),fun b e p => (v x).mpr ((a _).right b e p)⟩
#print axioms composedRun
#print axioms convertP
#print axioms convertRP
end SatReview.Gen.Hist.VM

import TableauStep
namespace SatReview.Gen.Hist.VM.Tableau
open Names Iso
structure Spec where
  code : Code
  limit : Clock
  time : Clock

def beginState (x w : Bits) : State := ⟨0,paired x w,[]⟩
def trace (p : Spec) (x w : Bits) := after p.code (beginState x w)
def acceptsAt (p : Spec) (x w : Bits) :=
  finalBit p.code (trace p x w (p.time.bound x.length)) = true
def language (p : Spec) : Language := fun x =>
  ∃ w : Bits, w.length ≤ p.limit.bound x.length ∧ acceptsAt p x w

def sandbox (m : Program) := machine (deterministicCode m) 3 (runBudget m.clock).clock
def maxInput (c : Clock) := (Budget.size.add (Budget.fixed 1)).add (Budget.size.add (clockBudget c))
def normalize (m : Program) (c : Clock) : Spec :=
  ⟨(sandbox m).code,c,(applyBudget (sandbox m).clock (maxInput c)).clock⟩

theorem padded (m : Program) (x : Bits) (t : Nat) (h : fuel (sandbox m) x ≤ t) :
    finalBit (sandbox m).code (after (sandbox m).code ⟨0,x,[]⟩ t) = (run m x []).fst := by
  have a := deterministicGuest m x []
  have b := machineLaw (k:=3) (x:=x) (runBudget m.clock).clock
    (a.weaken ((runBudget m.clock).covers _))
  cases b.image (t+1) (Nat.le_trans h (Nat.le_succ t)) [] with
  | intro v e => exact (readout _ _ _).symm.trans e.right

theorem equivalent (m : Program) (c : Clock) (x w : Bits) (h : w.length ≤ c.bound x.length) :
    acceptsAt (normalize m c) x w ↔ accepts m (paired x w) [] := by
  have e : (paired x w).length ≤ x.length+1+(x.length+c.bound x.length) := by
    rw [paired,unarySize,lenCat]
    exact Nat.add_le_add_left (Nat.add_le_add_left h _) _
  have u := Nat.le_trans (monotoneClock (sandbox m).clock e)
    ((applyBudget (sandbox m).clock (maxInput c)).covers _)
  unfold acceptsAt trace beginState accepts
  have v := padded m (paired x w) _ u
  exact ⟨fun a => v.symm.trans a,fun a => v.trans a⟩

theorem normal {L : Language} (h : InNP L) : ∃ p : Spec, ∀ x, L x ↔ language p x := by
  cases h with
  | intro m a =>
    cases a with
    | intro c b =>
      refine ⟨normalize m c,?_⟩
      intro x
      apply Iff.trans (b x)
      constructor
      · intro y
        cases y with
        | intro w e => exact ⟨w,e.left,(equivalent m c x w e.left).mpr e.right⟩
      intro y
      cases y with
      | intro w e => exact ⟨w,e.left,(equivalent m c x w e.left).mp e.right⟩
#print axioms padded
#print axioms equivalent
#print axioms normal
end SatReview.Gen.Hist.VM.Tableau

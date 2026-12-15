import SwapBound
namespace SatReview.Gen.Hist
open Names
variable {X Y Z : Type}
def independent (μ : CountSpace X) (ν : CountSpace Y) : CountSpace (X × Y) where
  total := fun f => μ.total (fun x => ν.total (fun y => f (x,y)))
  zero := (totalEq μ _ _ (fun _ => ν.zero)).trans μ.zero
  add := by
    intro f g
    refine Eq.trans ?_ (μ.add (fun x => ν.total (fun y => f (x,y)))
      (fun x => ν.total (fun y => g (x,y))))
    exact totalEq μ _ _ (fun _ => ν.add _ _)
  mono := fun _ _ h => μ.mono _ _ (fun _ => ν.mono _ _ (fun _ => h _))

def swappable (μ : CountSpace X) := ∀ (Z : Type) (ν : CountSpace Z), commute μ ν

theorem boolSwap : swappable boolCount := by
  intro Z ν f
  exact (ν.add (f false) (f true)).symm

theorem productSwap {μ : CountSpace X} {ν : CountSpace Y} (a : swappable μ) (b : swappable ν) :
    swappable (independent μ ν) := by
  intro Z σ f
  have t := totalEq μ
    (fun x => ν.total (fun y => σ.total (f (x,y))))
    (fun x => σ.total (fun z => ν.total (fun y => f (x,y) z)))
    (fun x => b _ σ (fun y => f (x,y)))
  exact t.trans (a _ σ (fun x z => ν.total (fun y => f (x,y) z)))

def sliceAt (i : Nat) (F : X → Nat → X) :=
  (∀ a, F a i = a) ∧ ∀ j, j ≠ i → ∀ a b, F a j = F b j

theorem sliceBound {μ : CountSpace X} (w : swappable μ) (b : X) (n i : Nat)
    (hi : i < n) (f g : (Nat → X) → Nat)
    (h : ∀ F : X → Nat → X, sliceAt i F →
      μ.total (fun x => f (F x)) ≤ μ.total (fun x => g (F x))) :
    (repeatCount μ b n).total f ≤ (repeatCount μ b n).total g := by
  induction n generalizing i f g with
  | zero => exact False.elim (Nat.not_lt_zero _ hi)
  | succ n ih =>
    let ν := repeatCount μ b n
    cases i with
    | zero =>
      have e (z : (Nat → X) → Nat) :
          (repeatCount μ b (n+1)).total z =
          ν.total (fun v => μ.total (fun x => z (pushSeq x v))) :=
        w _ ν (fun x v => z (pushSeq x v))
      rw [e,e]
      apply ν.mono
      intro v
      apply h (fun x => pushSeq x v)
      refine ⟨fun _ => rfl,?_⟩
      intro j p x y
      cases j with
      | zero => exact False.elim (p rfl)
      | succ _ => rfl
    | succ i =>
      apply μ.mono (fun x => ν.total (fun v => f (pushSeq x v)))
        (fun x => ν.total (fun v => g (pushSeq x v)))
      intro x
      apply ih i (Nat.lt_of_succ_lt_succ hi) _ _
      intro F p
      apply h (fun y => pushSeq x (F y))
      refine ⟨p.left,?_⟩
      intro j q a c
      cases j with
      | zero => rfl
      | succ j => exact p.right j (fun e => q (congrArg Nat.succ e)) a c
#print axioms boolSwap
#print axioms productSwap
#print axioms sliceBound
end SatReview.Gen.Hist

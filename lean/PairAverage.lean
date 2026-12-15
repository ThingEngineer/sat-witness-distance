import PairSwaps
namespace SatReview.Gen.Hist
open Names
variable {X : Type}
def diagonal (x : X) : DrawPair X := ((x,x),false)
def replica (μ : CountSpace X) := 2*cardinal μ

theorem pairAverage (μ : CountSpace X) (f : X → Nat) :
    (pairSpaceOf μ).total (fun a => f a.fst.fst) = replica μ * μ.total f := by
  have t := totalEq μ (fun x => μ.total (fun _ => f x + f x)) (fun x => replica μ * f x)
    (by
      intro x
      dsimp only
      rw [totalConst,← twiceN,replica,Rank.reassoc,Nat.mul_comm (f x),← Rank.reassoc])
  exact t.trans (totalScale μ _ f)

theorem primaryAverage (μ : CountSpace X) (b : X) (n : Nat) (f : (Nat → X) → Nat)
    (congr : ∀ x y : Nat → X, (∀ j, x j = y j) → f x = f y) :
    (repeatCount (pairSpaceOf μ) (diagonal b) n).total (withPrimary f) =
      (replica μ)^n * (repeatCount μ b n).total f := by
  induction n generalizing f with
  | zero => rw [Nat.pow_zero,Nat.one_mul]; rfl
  | succ n ih =>
    let ν := repeatCount (pairSpaceOf μ) (diagonal b) n
    let g := fun x => (repeatCount μ b n).total (fun v => f (pushSeq x v))
    have e : ∀ a : DrawPair X,
        ν.total (fun v => f (primary (pushSeq a v))) = (replica μ)^n * g a.fst.fst := by
      intro a
      have r := ih (fun v => f (pushSeq a.fst.fst v)) (by
        intro v z q
        apply congr
        intro j
        cases j with
        | zero => rfl
        | succ j => exact q j)
      refine Eq.trans ?_ r
      apply totalEq ν
      intro v
      apply congr
      intro j
      cases j <;> rfl
    have q := totalEq (pairSpaceOf μ) _ _ e
    rw [totalScale,pairAverage,← Rank.reassoc,← Nat.pow_succ] at q
    exact q

def monotoneBlocks (n : Nat) (w : Nat → X → Nat) (f : (Nat → X) → Nat) :=
  ∀ i, i < n → ∀ x y : Nat → X, (∀ j, j ≠ i → x j = y j) →
    w i (x i) ≤ w i (y i) → f x ≤ f y

theorem blockEq {n i : Nat} {w : Nat → X → Nat} {f : (Nat → X) → Nat}
    (o : monotoneBlocks n w f) (l : i < n) {x y : Nat → X}
    (same : ∀ j, j ≠ i → x j = y j) (this : x i = y i) : f x = f y :=
  Nat.le_antisymm (o i l x y same (Nat.le_of_eq (congrArg _ this)))
    (o i l y x (fun j p => (same j p).symm) (Nat.le_of_eq (congrArg _ this.symm)))

theorem pairProjection {n i : Nat} {w : Nat → X → Nat} {f : (Nat → X) → Nat}
    (o : monotoneBlocks n w f) (l : i < n) {F : DrawPair X → Nat → DrawPair X}
    (s : sliceAt i F) :
    let G := fun x => primary (F (diagonal x))
    sliceAt i G ∧ ∀ a,
      withPrimary f (F a) = f (G a.fst.fst) ∧
      withPrimary f (turnDraw i (F a)) = f (G a.fst.snd) := by
  let G := fun x => primary (F (diagonal x))
  have e (x : X) : G x i = x := by
    have t := s.left (diagonal x)
    exact congrArg (fun a : DrawPair X => a.fst.fst) t
  have u (a : DrawPair X) (x : X) (j : Nat) (p : j ≠ i) : primary (F a) j = G x j :=
    congrArg (fun z : DrawPair X => z.fst.fst) (s.right j p a (diagonal x))
  refine ⟨⟨e,fun j p x y => u (diagonal x) y j p⟩,?_⟩
  intro a
  constructor
  · apply blockEq o l (u a _)
    exact (congrArg (fun z : DrawPair X => z.fst.fst) (s.left a)).trans (e _).symm
  · apply blockEq o l
    · intro j p
      rw [primary,turnDraw,editAway _ _ _ _ p]
      exact u a _ j p
    · rw [primary,turnDraw,editHere,s.left]
      exact (e _).symm
#print axioms pairAverage
#print axioms primaryAverage
#print axioms blockEq
#print axioms pairProjection
end SatReview.Gen.Hist

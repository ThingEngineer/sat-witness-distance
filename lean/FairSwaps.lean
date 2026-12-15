import MarkCriterion
namespace SatReview.Gen.Hist
open Names
variable {X : Type} {μ : CountSpace X} {n : Nat}
def rises (d : Nat → X → Bool) (n : Nat) (x : X) :=
  sumFirst (fun i => bit (d i x)) n

structure FairMoves (μ : CountSpace X) (n : Nat) (flip : Nat → X → X)
    (d : Nat → X → Bool) : Prop where
  uniform : ∀ i, i < n → permutes μ (flip i)
  opposite : ∀ i, i < n → ∀ x, d i (flip i x) = !(d i x)
  stable : ∀ i, i < n → ∀ j, j < i → ∀ x, d j (flip i x) = d j x

variable {flip : Nat → X → X} {d : Nat → X → Bool}

theorem oppSum {i : Nat} (h : FairMoves μ n flip d) (l : i < n)
    (g : X → Nat) (fixed : ∀ x, g (flip i x) = g x) :
    2 * μ.total (fun x => g x*bit (d i x)) = μ.total g := by
  let f := fun x => g x*bit (d i x)
  rw [twiceN]
  have e := h.uniform i l f
  have c : μ.total (fun x => f (flip i x)) + μ.total f = μ.total g := by
    rw [← μ.add]
    apply totalEq
    intro x
    have z (y : X) : f y = g y*bit (d i y) := rfl
    rw [z,z,fixed,h.opposite i l]
    cases d i x
    · rw [show bit (!false) = 1 from rfl,show bit false = 0 from rfl,Nat.mul_one,Nat.mul_zero,Nat.add_zero]
    · rw [show bit (!true) = 0 from rfl,show bit true = 1 from rfl,Nat.mul_one,Nat.mul_zero,Nat.zero_add]
  rw [e] at c
  exact c

theorem pastFixed {i : Nat} (h : FairMoves μ n flip d) (l : i < n) (x : X) :
    rises d i (flip i x) = rises d i x :=
  sumCongr _ _ i (fun j t => congrArg bit (h.stable i l j t x))

def drift (d : Nat → X → Bool) (i : Nat) (x : X) := 2*rises d i x - i

theorem driftStep {i : Nat} (h : FairMoves μ n flip d) (l : i < n) :
    μ.total (fun x => square (drift d (i+1) x)) ≤
      μ.total (fun x => square (drift d i x)) + 4*cardinal μ := by
  let g := fun x => 2*drift d i x
  have fixed : ∀ x, g (flip i x) = g x := by
    intro x
    have t := pastFixed h l x
    exact congrArg (fun k => 2*(2*k-i)) t
  have u (x : X) : square (drift d (i+1) x) + g x ≤
      (square (drift d i x) + 4) + 2*(g x*bit (d i x)) := by
    have a := oneMore (by decide : 1 ≤ 2) i (rises d i x) (d i x)
    dsimp only [excessSq] at a
    rw [Nat.one_mul,Nat.one_mul,Nat.mul_one,Nat.mul_comm _ 2,Rank.reassoc 2] at a
    exact a
  have w := μ.mono _ _ u
  rw [μ.add,μ.add,μ.add,totalConst,totalScale μ 2 (fun a => g a*bit (d i a)),oppSum h l g fixed] at w
  rw [Nat.add_comm _ (μ.total g),Nat.add_comm (_ + _) (μ.total g)] at w
  exact plusCancel w
#print axioms oppSum
#print axioms pastFixed
#print axioms driftStep
end SatReview.Gen.Hist

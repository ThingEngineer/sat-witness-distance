import UpperTail
namespace SatReview.Gen.Hist
open Names
def failsEither (w : Coeff) (d n : Nat) (u : Draw) :=
  missesNet w d n u + tooLarge w d n u

theorem jointTail {w : Coeff} {d K k : Nat} (h : direction d K w) (p : 0 < k) :
    let n := 64*k
    2^k*(matrixSpace d n).total (failsEither w d n) ≤ 2*cardinal (matrixSpace d n) := by
  intro n
  unfold failsEither
  rw [CountSpace.add,Nat.mul_add,twiceN]
  exact Nat.add_le_add (lowerTail h k) (upperTail h p)

def tip (b : Bool) (j : Nat) := fun a : Bool => if a == b then j else 0

def symbolCount (K : Nat) : CountSpace (Bool → Nat) where
  total := fun f => sumFirst (fun j => f (tip false j) + f (tip true j)) (K+1)
  zero := (addConst 0 (K+1)).trans (Nat.mul_zero _)
  add := by
    intro f g
    rw [← addSums]
    exact sumCongr _ _ _ (fun j _ => swapPair _ _ _ _)
  mono := fun f g h => firstMono _ _ _ (fun i _ => Nat.add_le_add (h (tip false i)) (h (tip true i)))

def directions (d K : Nat) := repeatCount (symbolCount K) (tip false 0) d

theorem dirCard (d K : Nat) : cardinal (directions d K) = ((K+1)*2)^d := by
  have h : cardinal (symbolCount K) = (K+1)*2 := addConst 2 (K+1)
  exact (repeatCard (symbolCount K) (tip false 0) d).trans (congrArg (fun a => a^d) h)

def commute {α β : Type} (μ : CountSpace α) (ν : CountSpace β) :=
  ∀ f : α → β → Nat, μ.total (fun a => ν.total (f a)) =
    ν.total (fun b => μ.total (fun a => f a b))

theorem dirCommute {α : Type} (ν : CountSpace α) (d K : Nat) : commute (directions d K) ν := by
  induction d with
  | zero => exact fun f => rfl
  | succ d ih =>
    intro f
    let F := fun a b => (directions d K).total (fun v => f (pushSeq a v) b)
    have a := totalEq (symbolCount K)
      (fun a => (directions d K).total (fun v => ν.total (f (pushSeq a v))))
      (fun a => ν.total (F a)) (fun a => ih (fun v b => f (pushSeq a v) b))
    refine a.trans ?_
    have s := totalSum ν (K+1) (fun b j => F (tip false j) b + F (tip true j) b)
    refine Eq.trans ?_ s.symm
    exact sumCongr _ _ _ (fun j _ => (ν.add (F (tip false j)) (F (tip true j))).symm)

#print axioms jointTail
#print axioms dirCard
#print axioms dirCommute
end SatReview.Gen.Hist

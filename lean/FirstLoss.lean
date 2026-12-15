import TapeBlocks
namespace SatReview.Gen.Hist
open Names
variable {k t n l : Nat} {S : Type}

theorem riskStep (g f : Bits → Bool)
    (r : k*coinTotal t (fun b => bit (g b)) ≤ tapes t)
    (u : ∀ a : Bits, a.length = t → g a = false →
      k*failures l (fun b => f (a ++ b)) ≤ n*tapes l) :
    k*failures (t+l) f ≤ (n+1)*tapes (t+l) := by
  let b := fun a => bit (g a)
  let z := fun a => failures l (fun y => f (a ++ y))
  have h (a : Bits) (ht : a.length = t) :
      k*z a ≤ tapes l*(n+k*b a) := by
    rw [Nat.mul_comm (tapes l)]
    cases e : g a with
    | false =>
      have p : b a = 0 := by exact congrArg bit e
      rw [p,Nat.mul_zero]
      exact u a ht e
    | true =>
      have p : b a = 1 := by exact congrArg bit e
      rw [p,Nat.mul_one]
      exact Nat.mul_le_mul (Nat.le_add_left _ _)
        (maxCount l (fun y => !(f (a ++ y))))
  have v := coinMono t (fun a => k*z a) (fun a => tapes l*(n+k*b a)) h
  rw [coinScale,coinScale,coinAdd,coinConst,coinScale] at v
  have a := Nat.le_trans v (Nat.mul_le_mul_left _ (Nat.add_le_add_left r (n*tapes t)))
  rw [← Nat.succ_mul,Nat.mul_comm (tapes l),Rank.reassoc] at a
  rw [failures,coinSplit,tapeMul]
  exact a

def adaptive (t : Nat) (step : S → Bits → S) (finish : S → Bool) :
    Nat → S → Bits → Bool
  | 0, s, _ => finish s
  | n+1, s, b => adaptive t step finish n (step s (b.take t)) (b.drop t)

theorem firstLoss (step : S → Bits → S) (finish : S → Bool)
    (live : Nat → S → Prop)
    (done : ∀ s, live 0 s → finish s = true)
    (stage : ∀ j s, live (j+1) s → ∃ mark : Bits → Bool,
      k*coinTotal t (fun b => bit (mark b)) ≤ tapes t ∧
      ∀ b : Bits, b.length = t → mark b = false → live j (step s b))
    (n : Nat) (s : S) (ok : live n s) :
    k*failures (n*t) (adaptive t step finish n s) ≤ n*tapes (n*t) := by
  induction n generalizing s with
  | zero =>
    rw [Nat.zero_mul,Nat.zero_mul,failures,coinTotal,adaptive,done s ok]
    rw [show bit (!true) = 0 from rfl,Nat.mul_zero]
    exact Nat.le_refl _
  | succ j ih =>
    cases stage j s ok with
    | intro mark v =>
      rw [Nat.succ_mul,Nat.add_comm (j*t)]
      apply riskStep mark _ v.left
      intro a h e
      have w := ih _ (v.right a h e)
      have eq := coinEq (j*t)
        (fun b => bit (!adaptive t step finish (j+1) s (a ++ b)))
        (fun b => bit (!adaptive t step finish j (step s a) b)) (by
          intro b _
          dsimp only
          rw [adaptive,(tapeParts a b t h).left,(tapeParts a b t h).right])
      rw [failures,eq]
      exact w
#print axioms riskStep
#print axioms firstLoss
end SatReview.Gen.Hist

import Slope
namespace SatReview.Gen.Hist
open Names
structure CountSpace (α : Type) where
  total : (α → Nat) → Nat
  zero : total (fun _ => 0) = 0
  add : ∀ f g, total (fun a => f a + g a) = total f + total g
  mono : ∀ f g, (∀ a, f a ≤ g a) → total f ≤ total g

variable {α : Type}
theorem totalEq (μ : CountSpace α) (f g : α → Nat) (h : ∀ a, f a = g a) :
    μ.total f = μ.total g :=
  Nat.le_antisymm (μ.mono _ _ (fun a => Nat.le_of_eq (h a)))
    (μ.mono _ _ (fun a => Nat.le_of_eq (h a).symm))

theorem totalScale (μ : CountSpace α) (n : Nat) (f : α → Nat) :
    μ.total (fun a => n*f a) = n*μ.total f := by
  induction n with
  | zero =>
    rw [Nat.zero_mul]
    exact (totalEq μ _ _ (fun a => Nat.zero_mul (f a))).trans μ.zero
  | succ n ih =>
    have e := totalEq μ (fun a => (n+1)*f a) (fun a => n*f a + f a) (fun a => Nat.succ_mul n (f a))
    rw [e,μ.add,ih,Nat.succ_mul]

theorem totalSum (μ : CountSpace α) (n : Nat) (f : α → Nat → Nat) :
    μ.total (fun a => sumFirst (f a) n) = sumFirst (fun j => μ.total (fun a => f a j)) n := by
  induction n with
  | zero => exact μ.zero
  | succ n ih =>
    rw [sumFirst]
    exact (μ.add (fun a => sumFirst (f a) n) (fun a => f a n)).trans
      (congrArg (fun k => k+μ.total (fun a => f a n)) ih)

def cardinal (μ : CountSpace α) := μ.total (fun _ => 1)

theorem totalConst (μ : CountSpace α) (n : Nat) :
    μ.total (fun _ => n) = n*cardinal μ :=
  (totalEq μ _ (fun _ => n*1) (fun _ => (Nat.mul_one _).symm)).trans (totalScale μ n _)

def pushSeq (a : α) (v : Nat → α) : Nat → α
  | 0 => a
  | k+1 => v k

def pointCount (b : α) : CountSpace α :=
  ⟨fun f => f b,rfl,fun _ _ => rfl,fun _ _ h => h b⟩

def joinCount (μ : CountSpace α) (ν : CountSpace (Nat → α)) : CountSpace (Nat → α) where
  total := fun f => μ.total (fun a => ν.total (fun v => f (pushSeq a v)))
  zero := (totalEq μ _ _ (fun _ => ν.zero)).trans μ.zero
  add := by
    intro f g
    refine Eq.trans ?_ (μ.add (fun a => ν.total (fun v => f (pushSeq a v)))
      (fun a => ν.total (fun v => g (pushSeq a v))))
    exact totalEq μ _ _ (fun a => ν.add _ _)
  mono := fun _ _ h => μ.mono _ _ (fun a => ν.mono _ _ (fun v => h (pushSeq a v)))

def repeatCount (μ : CountSpace α) (b : α) : Nat → CountSpace (Nat → α)
  | 0 => pointCount (fun _ => b)
  | n+1 => joinCount μ (repeatCount μ b n)

def boolCount : CountSpace Bool :=
  ⟨fun f => f false + f true,rfl,fun _ _ => swapPair _ _ _ _,
    fun _ _ h => Nat.add_le_add (h false) (h true)⟩

def rowCount (d : Nat) := repeatCount boolCount false d
def matrixSpace (d n : Nat) := repeatCount (rowCount d) (fun _ => false) n

#print axioms totalEq
#print axioms totalScale
#print axioms totalSum
#print axioms totalConst
end SatReview.Gen.Hist

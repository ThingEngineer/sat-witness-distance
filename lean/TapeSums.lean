import RestrictedFamily
namespace SatReview.Gen.Hist
open Names
def coinTotal : Nat → (Bits → Nat) → Nat
  | 0, f => f []
  | n+1, f => coinTotal n (fun b => f (false::b)) + coinTotal n (fun b => f (true::b))

theorem coinZero (n : Nat) : coinTotal n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [coinTotal,ih]

theorem coinAdd (n : Nat) (f g : Bits → Nat) :
    coinTotal n (fun b => f b + g b) = coinTotal n f + coinTotal n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [coinTotal,coinTotal,coinTotal,ih (fun b => f (false::b)) (fun b => g (false::b)),
        ih (fun b => f (true::b)) (fun b => g (true::b))]
    rw [Nat.add_assoc,Nat.add_assoc,Nat.add_left_comm (coinTotal n (fun b => g (false::b)))]

theorem coinMono (n : Nat) (f g : Bits → Nat) (h : ∀ b : Bits, b.length = n → f b ≤ g b) :
    coinTotal n f ≤ coinTotal n g := by
  induction n generalizing f g with
  | zero => exact h [] rfl
  | succ n ih =>
    rw [coinTotal,coinTotal]
    exact Nat.add_le_add (ih _ _ (fun b l => h _ (congrArg Nat.succ l)))
      (ih _ _ (fun b l => h _ (congrArg Nat.succ l)))

theorem coinEq (n : Nat) (f g : Bits → Nat) (h : ∀ b : Bits, b.length = n → f b = g b) :
    coinTotal n f = coinTotal n g :=
  Nat.le_antisymm (coinMono n f g (fun b l => Nat.le_of_eq (h b l)))
    (coinMono n g f (fun b l => Nat.le_of_eq (h b l).symm))

def fairBits (n : Nat) : CountSpace Bits :=
  ⟨coinTotal n,coinZero n,coinAdd n,fun f g h => coinMono n f g (fun b _ => h b)⟩

theorem coinScale (n j : Nat) (f : Bits → Nat) :
    coinTotal n (fun b => j*f b) = j*coinTotal n f := totalScale (fairBits n) j f

theorem coinCard (n : Nat) : cardinal (fairBits n) = tapes n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tapes,← ih]
    rfl

theorem coinConst (n j : Nat) : coinTotal n (fun _ => j) = j*tapes n := by
  rw [← coinCard]
  exact totalConst (fairBits n) j

theorem coinSplit (k l : Nat) (f : Bits → Nat) :
    coinTotal (k+l) f = coinTotal k (fun a => coinTotal l (fun b => f (a ++ b))) := by
  induction k generalizing f with
  | zero => rw [Nat.zero_add]; rfl
  | succ k ih =>
    rw [Nat.succ_add,coinTotal,coinTotal,ih,ih]
    rfl

theorem coinSwap (k l : Nat) (f : Bits → Bits → Nat) :
    coinTotal k (fun a => coinTotal l (f a)) =
    coinTotal l (fun b => coinTotal k (fun a => f a b)) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    rw [coinTotal,ih (fun a => f (false::a)),ih (fun a => f (true::a))]
    exact (coinAdd l _ _).symm

theorem tapeMul (k l : Nat) : tapes (k+l) = tapes k * tapes l := by
  rw [tapeCard,tapeCard,tapeCard,powerSum]
#print axioms coinZero
#print axioms coinAdd
#print axioms coinMono
#print axioms coinEq
#print axioms coinScale
#print axioms coinCard
#print axioms coinConst
#print axioms coinSplit
#print axioms coinSwap
#print axioms tapeMul
end SatReview.Gen.Hist

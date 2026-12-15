import FiniteMass
namespace SatReview.Gen.Hist
open Names
variable {α : Type}
def editSeq (u : α → α) : Nat → (Nat → α) → Nat → α
  | 0, v => pushSeq (u (v 0)) (fun j => v (j+1))
  | i+1, v => pushSeq (v 0) (editSeq u i (fun j => v (j+1)))

theorem editHere (u : α → α) (i : Nat) (v : Nat → α) : editSeq u i v i = u (v i) := by
  induction i generalizing v with
  | zero => rfl
  | succ _ ih => exact ih (fun j => v (j+1))

theorem editAway (u : α → α) (i : Nat) (v : Nat → α) (j : Nat) (h : j ≠ i) :
    editSeq u i v j = v j := by
  induction i generalizing j v with
  | zero =>
    cases j with
    | zero => exact False.elim (h rfl)
    | succ j => rfl
  | succ i ih =>
    cases j with
    | zero => rfl
    | succ j => exact ih _ j (fun e => h (congrArg Nat.succ e))

def permutes (μ : CountSpace α) (u : α → α) :=
  ∀ f, μ.total (fun a => f (u a)) = μ.total f

theorem permuteEdit {μ : CountSpace α} {u : α → α} (b : α)
    (p : permutes μ u) (n i : Nat) (l : i < n) :
    permutes (repeatCount μ b n) (editSeq u i) := by
  induction n generalizing i with
  | zero => exact False.elim (Nat.not_lt_zero _ l)
  | succ n ih =>
    intro f
    cases i with
    | zero => exact p (fun a => (repeatCount μ b n).total (fun v => f (pushSeq a v)))
    | succ i =>
      exact totalEq μ _ _ (fun a => ih i (Nat.lt_of_succ_lt_succ l)
        (fun v => f (pushSeq a v)))

def flipChoice (i t : Nat) := editSeq (editSeq (fun b : Bool => !b) i) t

theorem flipPermutes {d n i t : Nat} (a : i < d) (b : t < n) :
    permutes (matrixSpace d n) (flipChoice i t) :=
  permuteEdit (μ:=rowCount d) (fun _ => false) (permuteEdit (μ:=boolCount) (u:=fun b => !b) false (fun f => Nat.add_comm (f true) (f false)) _ _ a) _ _ b

theorem repeatCard (μ : CountSpace α) (b : α) (n : Nat) :
    cardinal (repeatCount μ b n) = cardinal μ ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.pow_succ,← ih]
    exact totalConst μ (cardinal (repeatCount μ b n))

#print axioms editHere
#print axioms editAway
#print axioms permuteEdit
#print axioms flipPermutes
#print axioms repeatCard
end SatReview.Gen.Hist

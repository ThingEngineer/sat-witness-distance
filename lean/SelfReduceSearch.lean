import SelfReduceSpace
namespace SatReview.Gen.Hist.VM.SelfReduce
open Names Iso
abbrev Judge := Bits → Bits → Bool
def step (n : Nat) (d : Judge) (s : Node) (b : Bits) :=
  SelfReduce.next s (d (query n s) b)

def search (n t : Nat) (d : Judge) : Nat → Node → Bits → Node
  | 0,s,_ => s
  | j+1,s,b => search n t d j (step n d s (b.take t)) (b.drop t)

variable {n j L : Nat} {g : CNF n} {s : Node} (t : Nat) (d : Judge)

theorem confirms (g : CNF n) (j : Nat) (s : Node) (b : Bits) :
    valid g (search n t d j s b) = adaptive t (step n d) (valid g) j s b := by
  induction j generalizing s b with
  | zero => rfl
  | succ _ ih => exact ih _ _

theorem ends (u : Fits n L j s) (b : Bits) :
    Fits n L 0 (search n t d j s b) := by
  induction j generalizing s b with
  | zero => exact u
  | succ j ih => exact ih (nextFits u _) _

theorem divide (b : Bits) (k l : Nat) (e : b.length = k+l) :
    (b.take k).length = k ∧ (b.drop k).length = l := by
  induction k generalizing b with
  | zero => rw [Nat.zero_add] at e; exact ⟨rfl,e⟩
  | succ k ih =>
    rw [Nat.succ_add] at e
    cases b with
    | nil => cases e
    | cons v b =>
      have u := ih b (Nat.succ.inj e)
      exact ⟨congrArg Nat.succ u.left,u.right⟩

theorem deterministic (a : ∀ y, y.length ≤ space n L → ∀ b : Bits, b.length = t →
    (d y b = true ↔ satLanguage y)) (h : Live g j s) (u : Fits n L j s)
    (b : Bits) (e : b.length = j*t) : valid g (search n t d j s b) = true := by
  induction j generalizing s b with
  | zero => exact done h
  | succ j ih =>
    rw [Nat.succ_mul,Nat.add_comm] at e
    have v := divide b t _ e
    have w := a _ (queryFits u) (b.take t) v.left
    apply ih (advance h _ w) (nextFits u _) (b.drop t)
    exact v.right
#print axioms confirms
#print axioms ends
#print axioms divide
#print axioms deterministic
end SatReview.Gen.Hist.VM.SelfReduce

import ForgeScheduled
namespace SatReview.Gen.Hist.VM.Forge
open Names Iso Aff Selector Schedule Query
-- Fresh name growth is bounded by actual emitted rows, including terminal rows.
variable {α β : Type} {k l : Nat}
def Meter (p : Build α k) := ∀ i, (p i).next ≤ i+(p i).rows.length

theorem unitM (x : α) : Meter (Gen.done x) := fun _ => Nat.le_refl _
theorem seqM {p : Build α k} {q : α → Build β l}
    (u : Meter p) (v : ∀ x, Meter (q x)) : Meter (seqB p q) := by
  intro i
  have e : (seqB p q i).rows = (p i).rows ++ (q (p i).value (p i).next).rows := rfl
  rw [e,rowLen,← Nat.add_assoc]
  exact Nat.le_trans (v _ _) (Nat.add_le_add_right (u i) _)

theorem resetM {p : Build α k} {e : k = l}
    (u : Meter p) : Meter (resetCost p e) := u
theorem stepM {p : Nat → α → Build α k} {x : α} {n : Nat}
    (u : ∀ j a, Meter (p j a)) : Meter (steps p x n) := by
  induction n with
  | zero => exact unitM _
  | succ n ih => exact seqM ih (u n)

theorem eachM {p : α → Build β 0} (u : ∀ a, Meter (p a)) (xs : List α) :
    Meter (eachA p xs) := by
  induction xs with
  | nil => exact unitM _
  | cons x xs ih => exact seqM (u x) (fun _ => seqM ih (fun _ => unitM _))

theorem forMetr {p : α → Build Unit 0} {xs : List α} (u : ∀ a, Meter (p a)) :
    Meter (forA xs p) := seqM (eachM u xs) (fun _ => unitM _)
#print axioms unitM
#print axioms seqM
#print axioms resetM
#print axioms stepM
#print axioms eachM
#print axioms forMetr
end SatReview.Gen.Hist.VM.Forge

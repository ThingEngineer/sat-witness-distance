import ScoreCover
namespace SatReview.Gen.Hist
open Names
theorem farApart (g a b : Nat) : bit (prominent a g b) ≤ apart g a b := by
  unfold apart
  cases Nat.lt_or_ge g (delta a b) with
  | inl h =>
    rw [decide_eq_true h]
    cases prominent a g b <;> decide
  | inr h =>
    have u := deltaBounds a b
    have t : ¬(a+g < b ∨ b+g < a) := by
      intro e
      cases e with
      | inl l => exact Nat.not_le_of_gt l (Nat.le_trans u.right (Nat.add_le_add_left h _))
      | inr l => exact Nat.not_le_of_gt l (Nat.le_trans u.left (Nat.add_le_add_left h _))
    rw [prominent,decide_eq_false t]
    exact Nat.zero_le _

theorem spreadByCenters {P g H : Nat} {f : Nat → Nat}
    (h : ∀ N, P ≤ H * farCount N g f 0 P) : spread (addresses P) f g H := by
  unfold spread
  rw [addressCount]
  let c := fun i => sumFirst (fun j => apart g (f i) (f j)) P
  have u (i : Nat) : P ≤ H*c i := by
    apply Nat.le_trans (h (f i))
    apply Nat.mul_le_mul_left
    rw [farSum]
    apply firstMono
    intro j _
    dsimp only
    rw [Nat.zero_add]
    exact farApart _ _ _
  have v := firstMono (fun _ => P) (fun i => H*c i) P (fun i _ => u i)
  rw [addConst,scaleSum] at v
  exact v

theorem spreadByGrid {D d W g m n : Nat} {f : Nat → Nat}
    (hm : 0 < m) (hn : 0 < n)
    (p : PaperBounds D d W g f (rectangle (m*n) n) ((m*n)*(m*n))) :
    spread (addresses (m*n)) f g (D^10) := by
  apply spreadByCenters
  intro N
  apply Nat.le_trans _ (paperRate (N:=N) hm hn p)
  rw [twiceN]
  exact Nat.le_add_right _ _
#print axioms farApart
#print axioms spreadByCenters
#print axioms spreadByGrid
end SatReview.Gen.Hist

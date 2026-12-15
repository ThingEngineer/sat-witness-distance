import Partition
namespace SatReview.Gen.Hist
open Names
theorem gapEq {x y t : Nat} (e : x+t = y) : delta x y = t ∧ delta y x = t := by
  rw [← e]
  have p := Nat.le_add_right x t
  have q : x+t-x = t := Rank.cancelEq ((widthSplit p).trans rfl)
  unfold delta
  rw [if_pos p,q]
  cases Nat.lt_or_ge x (x+t) with
  | inl h => rw [if_neg (Nat.not_le_of_gt h)]; exact ⟨rfl,rfl⟩
  | inr h =>
    have ht : t = 0 := Rank.cancelEq (Nat.le_antisymm h p)
    rw [ht,Nat.add_zero,if_pos (Nat.le_refl _),Nat.sub_self]
    exact ⟨rfl,rfl⟩

theorem crossDelta {x y u v : Nat} (e : x+2*v = y+2*u) :
    delta x y = 2*delta u v := by
  have side {a b m n : Nat} (h : a+2*n = b+2*m) (le : m ≤ n) :
      a+2*(n-m) = b := by
    apply Rank.cancelEq (a:=2*m)
    rw [Nat.add_comm _ b,← h,Nat.add_left_comm,← Nat.mul_add,widthSplit le]
  cases Nat.lt_or_ge u v with
  | inl l =>
    have p := Nat.le_of_lt l
    rw [(gapEq (side e p)).left,(gapEq (widthSplit p)).left]
  | inr l => rw [(gapEq (side e.symm l)).right,(gapEq (widthSplit l)).right]

def part (w : Bool → Nat) (x X y Y b : Bool) :=
  if (x == X || y == Y) then 0 else w (if x == y then !b else b)

theorem crossGate (w : Bool → Nat) (x X y Y : Bool) :
    (2*w (!(x && y)) + 2*w (!(X && Y))) + 2*part w x X y Y false =
    (2*w (!(X && y)) + 2*w (!(x && Y))) + 2*part w x X y Y true := by
  have same (a b : Nat) : a+b+0 = b+a+0 := Nat.add_comm a b
  have left (a b : Nat) : a+b+a = a+a+b := Nat.add_right_comm a b a
  have right (a b : Nat) : b+a+a = a+a+b := (Nat.add_assoc b a a).trans (Nat.add_comm b _)
  cases x <;> cases X <;> cases y <;> cases Y <;>
    first | rfl | exact same _ _ | exact left _ _ | exact right _ _ |
      exact (left _ _).symm | exact (right _ _).symm

#print axioms gapEq
#print axioms crossDelta
#print axioms crossGate
end SatReview.Gen.Hist

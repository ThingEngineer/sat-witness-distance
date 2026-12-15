import FourCorners
namespace SatReview.Gen.Hist
open Names
def linear (C y : Nat) := C*y + y*C
def square (y : Nat) := y*y

theorem young (x y : Nat) : linear x y ≤ square x + square y := by
  have le {u v : Nat} (e : u ≤ v) : linear u v ≤ square u + square v := by
    cases Nat.le.dest e with
    | intro t eq =>
      rw [← eq]
      unfold linear square
      rw [Nat.mul_add,Rank.addProduct,Rank.addProduct,Nat.mul_add u u t,Nat.mul_add t,
        Nat.add_assoc (u*u),Nat.add_left_comm (u*t),Nat.add_assoc (u*u) (u*t)]
      exact Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left
        (Nat.le_add_right _ _) _) _) _
  cases Nat.lt_or_ge x y with
  | inl l => exact le (Nat.le_of_lt l)
  | inr h =>
    have a := le h
    unfold linear at a
    rw [Nat.add_comm, Nat.add_comm (square y)] at a
    exact a

theorem momentPoint (N g A C : Nat) (f : Nat → Nat) (b : Box) :
    linear C (A*mixed f b) ≤ linear C (A*four g) +
      (square (A*mixed f b) + square C*hits N g f b) := by
  cases e : hits N g f b with
  | zero =>
    have u : hits N g f b = 0 := e
    have p := Nat.mul_le_mul_left A (quietBox u)
    exact Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left _ p)
      (Nat.mul_le_mul_right _ p)) (Nat.le_add_right _ _)
  | succ k =>
    have a := young C (A*mixed f b)
    rw [Nat.add_comm] at a
    rw [Nat.mul_succ]
    exact Nat.le_trans a (Nat.le_trans (Nat.add_le_add_left (Nat.le_add_left _ _) _)
      (Nat.le_add_left _ _))

#print axioms young
#print axioms momentPoint
end SatReview.Gen.Hist

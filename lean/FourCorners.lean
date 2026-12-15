import MarginRound
namespace SatReview.Gen.Hist
open Names
-- Absolute mixed difference of four nonnegative loss values.
def delta (x y : Nat) := if x ≤ y then y-x else x-y
structure Box where
  ul : Nat
  ur : Nat
  ll : Nat
  lr : Nat
def mixed (f : Nat → Nat) (b : Box) :=
  delta (f b.ul + f b.lr) (f b.ur + f b.ll)
def hits (N g : Nat) (f : Nat → Nat) (b : Box) :=
  let h := fun j => bit (prominent N g (f j))
  (h b.ul + h b.lr) + (h b.ur + h b.ll)

theorem plusCancel {a x y : Nat} (h : a+x ≤ a+y) : x ≤ y := by
  cases Nat.lt_or_ge y x with
  | inr ge => exact ge
  | inl lt => exact False.elim (Nat.not_le_of_gt (Nat.add_lt_add_left lt a) h)

theorem underDelta {x y u : Nat} (h : x ≤ y+u) (k : y ≤ x+u) : delta x y ≤ u := by
  have sub {a b : Nat} (ab : a ≤ b) (bound : b ≤ a+u) : b-a ≤ u := by
    apply plusCancel (a:=a)
    rw [widthSplit ab]
    exact bound
  unfold delta
  cases Nat.lt_or_ge y x with
  | inr ge => rw [if_pos ge]; exact sub ge k
  | inl lt => rw [if_neg (Nat.not_le_of_gt lt)]; exact sub (Nat.le_of_lt lt) h

theorem quiet {N g x : Nat} (h : bit (prominent N g x) = 0) :
    x ≤ N+g ∧ N ≤ x+g := by
  have no (p : N+g < x ∨ x+g < N) : False := by
    unfold prominent at h
    rw [decide_eq_true p] at h
    cases h
  exact ⟨(Nat.lt_or_ge (N+g) x).elim (fun l => False.elim (no (Or.inl l))) id,
    (Nat.lt_or_ge (x+g) N).elim (fun l => False.elim (no (Or.inr l))) id⟩

def four (g : Nat) := g+g+(g+g)
theorem crossBound {N g x y : Nat} (h : x ≤ N+g) (k : N ≤ y+g) : x ≤ y+(g+g) := by
  rw [← Nat.add_assoc]
  exact Nat.le_trans h (Nat.add_le_add_right k _)

theorem quietBox {N g : Nat} {f : Nat → Nat} {b : Box}
    (h : hits N g f b = 0) : mixed f b ≤ four g := by
  have both {x y : Nat} (e : x+y = 0) : x = 0 ∧ y = 0 :=
    ⟨Nat.eq_zero_of_le_zero (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq e)),
     Nat.eq_zero_of_le_zero (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq e))⟩
  unfold hits at h
  have u := both h
  have p := quiet (both u.left).left
  have q := quiet (both u.left).right
  have r := quiet (both u.right).left
  have s := quiet (both u.right).right
  apply underDelta
  · have a := Nat.add_le_add (crossBound p.left r.right) (crossBound q.left s.right)
    rw [swapPair] at a
    exact a
  · have a := Nat.add_le_add (crossBound r.left p.right) (crossBound s.left q.right)
    rw [swapPair] at a
    exact a

#print axioms plusCancel
#print axioms underDelta
#print axioms quiet
#print axioms crossBound
#print axioms quietBox
end SatReview.Gen.Hist

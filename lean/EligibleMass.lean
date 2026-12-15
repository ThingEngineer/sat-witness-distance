import AdaptiveSuccess
namespace SatReview.Gen.Hist
open Names
variable {u v n t P : Nat} {f : Nat → Bits → Bool}
def eligibleCount (u v n t P : Nat) (f : Nat → Bits → Bool) (b : Bits) :=
  sumFirst (fun i => bit (eligible u v n t (f i) b)) P

def enoughMarks (u v t P : Nat) (f : Nat → Bits → Bool) :=
  ∀ b : Bits, b.length = t →
    (2*(v+1)+1)*P ≤ 2*u*sumFirst (fun i => bit (f i b)) P

theorem countCap (t : Nat) (f : Bits → Bool) (n : Nat) (b : Bits) : markCount t f n b ≤ n := by
  induction n generalizing b with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [markCount]
    have l : bit (f (b.take t)) ≤ 1 := by cases f (b.take t) <;> decide
    exact Nat.add_le_add (ih _) l

theorem eligibleCap (u v n t : Nat) (f : Bits → Bool) (b : Bits) :
    2*u*markCount t f n b ≤ 2*(v+1)*n + (2*u*n)*bit (eligible u v n t f b) := by
  unfold eligible
  cases Decidable.em ((v+1)*n ≤ u*markCount t f n b) with
  | inl p =>
    rw [decide_eq_true p,show bit true = 1 from rfl,Nat.mul_one]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (countCap t f n b)) (Nat.le_add_left _ _)
  | inr p =>
    have l : u*markCount t f n b ≤ (v+1)*n := by
      cases Nat.lt_or_ge (u*markCount t f n b) ((v+1)*n) with
      | inl q => exact Nat.le_of_lt q
      | inr q => exact False.elim (p q)
    rw [Rank.reassoc,Rank.reassoc 2 (v+1)]
    exact Nat.le_trans (Nat.mul_le_mul_left 2 l) (Nat.le_add_right _ _)

theorem massMany (h : enoughMarks u v t P f) (n : Nat) (b : Bits) (l : b.length = n*t) :
    n*((2*(v+1)+1)*P) ≤ 2*u*sumFirst (fun i => markCount t (f i) n b) P := by
  induction n generalizing b with
  | zero => rw [Nat.zero_mul]; exact Nat.zero_le _
  | succ n ih =>
    rw [Nat.succ_mul,Nat.add_comm (n*t)] at l
    have a : (b.take t).length = t ∧ (b.drop t).length = n*t := by
      generalize n*t = k at *
      clear h ih
      induction t generalizing b with
      | zero => rw [Nat.zero_add] at l; exact ⟨rfl,l⟩
      | succ t ih =>
        cases b with
        | nil => rw [Nat.succ_add] at l; cases l
        | cons x b =>
          rw [List.length_cons,Nat.succ_add] at l
          have w := ih b (Nat.succ.inj l)
          exact ⟨congrArg Nat.succ w.left,w.right⟩
    have w := Nat.add_le_add (ih _ a.right) (h _ a.left)
    rw [← Nat.mul_add,← addSums,← Nat.succ_mul] at w
    exact w

theorem manyEligible (h : enoughMarks u v t P f) (pos : 0 < n)
    (b : Bits) (l : b.length = n*t) :
    P ≤ 2*u*eligibleCount u v n t P f b := by
  let z := fun i => markCount t (f i) n b
  let m := fun i => bit (eligible u v n t (f i) b)
  have q := firstMono (fun i => 2*u*z i) (fun i => 2*(v+1)*n + (2*u*n)*m i)
    P (fun i _ => eligibleCap u v n t (f i) b)
  rw [scaleSum,addSums,addConst,scaleSum] at q
  have w := Nat.le_trans (massMany h n b l) q
  rw [Nat.succ_mul,Nat.mul_add,← Rank.reassoc n (2*(v+1)),
      Nat.mul_comm n (2*(v+1)),Nat.mul_comm P,
      Nat.mul_comm (2*u) n,Rank.reassoc n (2*u)] at w
  exact Nat.le_of_mul_le_mul_left (plusCancel w) pos
#print axioms countCap
#print axioms eligibleCap
#print axioms massMany
#print axioms manyEligible
end SatReview.Gen.Hist

import Decode
namespace SatReview.Gen.Names
-- Signed score N - loss. A match costs zero, a mismatch costs two,
-- and an omitted position costs one, giving it zero signed contribution.
def slotLoss (a : Env) (j : Nat) (z : Bool) (x : Wire) : Nat :=
  if x.plain then 1 else if x.id = 0 then 2*bit (xor2 z (a 0))
  else if x.id < j then 2*bit (xor2 z (!(a 0))) else 2*bit (xor2 z (a x.id))

def Near (x y b : Nat) := x ≤ y+b ∧ y ≤ x+b

theorem nearAdd {x y a u v b : Nat} (p : Near x y a) (q : Near u v b) :
    Near (x+u) (y+v) (a+b) := by
  have l := Nat.add_le_add p.left q.left
  have r := Nat.add_le_add p.right q.right
  rw [swapPair] at l r
  exact ⟨l,r⟩

theorem nearGrow {x y a b : Nat} (h : Near x y a) (g : a ≤ b) : Near x y b :=
  ⟨Nat.le_trans h.left (Nat.add_le_add_left g _),Nat.le_trans h.right (Nat.add_le_add_left g _)⟩

theorem activeRead (a : Env) (n : Nat) : active a (aux n) = (a n == a 0) := by
  unfold active av readW
  have e (m : Nat) : (a (liftA (aux m)).id == (liftA (aux m)).pos) = a m := by
    have h : (a m == true) = a m := by cases a m <;> rfl
    exact h
  rw [e]
  exact congrArg (fun t => a n == t) (e 0)

theorem oneSlot (a : Env) (j : Nat) (z : Bool) (x : Wire) :
    Near (2*bit (xor2 z (a x.id))) (slotLoss a j z x) (bit x.plain + cutFee a j x) := by
  unfold slotLoss cutFee treeFee
  cases x.plain with
  | true =>
    rw [if_pos (Eq.refl true),if_pos (Eq.refl true)]
    cases Nat.lt_or_ge x.id j with
    | inl lt => rw [if_pos lt]; cases z <;> cases a x.id <;> unfold Near <;> decide
    | inr ge => rw [if_neg (fun l => Nat.not_le_of_gt l ge)]; cases z <;> cases a x.id <;> unfold Near <;> decide
  | false =>
    cases decEq x.id 0 with
    | isTrue e =>
      rw [e,if_pos (Eq.refl 0),if_pos (Eq.refl 0)]
      cases Nat.lt_or_ge 0 j with
      | inl lt => rw [if_pos lt]; exact ⟨Nat.le_refl _,Nat.le_refl _⟩
      | inr ge => rw [if_neg (fun l => Nat.not_le_of_gt l ge)]; exact ⟨Nat.le_refl _,Nat.le_refl _⟩
    | isFalse e =>
      rw [if_neg e,if_neg e]
      cases Nat.lt_or_ge x.id j with
      | inl lt =>
        rw [if_pos lt,if_pos lt,activeRead]
        cases z <;> cases a x.id <;> cases a 0 <;> unfold Near <;> decide
      | inr ge =>
        have h : ¬ x.id < j := fun l => Nat.not_le_of_gt l ge
        rw [if_neg h,if_neg h]
        exact ⟨Nat.le_refl _,Nat.le_refl _⟩

def sumFirst (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => sumFirst f k + f k

theorem shiftSum (f : Nat → Nat) (n : Nat) :
    sumFirst f (n+1) = f 0 + sumFirst (fun i => f (i+1)) n := by
  induction n with
  | zero => exact Nat.zero_add _
  | succ n ih =>
    rw [sumFirst,ih,Nat.add_assoc,sumFirst]

theorem indexed (xs : Bus) (f : Wire → Nat) :
    sumFirst (fun n => f (xs.getD n R)) xs.length = weigh f xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons,shiftSum,weigh,← ih]
    rfl

theorem plainCount (xs : Bus) : weigh (fun x => bit x.plain) xs = count xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [weigh,count,ih]

theorem twiceDist (z v : Env) (n : Nat) :
    sumFirst (fun i => 2*bit (xor2 (z i) (v i))) n = 2*dist z v n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumFirst,ih,dist,Nat.mul_add]

theorem sumNear (f g r t : Nat → Nat) (n : Nat)
    (h : ∀ i, i < n → Near (f i) (g i) (r i + t i)) :
    Near (sumFirst f n) (sumFirst g n) (sumFirst r n + sumFirst t n) := by
  induction n with
  | zero => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | succ n ih =>
    rw [sumFirst,sumFirst,sumFirst,sumFirst,swapPair]
    exact nearAdd (ih (fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self n))))
      (h n (Nat.lt_succ_self _))
#print axioms nearAdd
#print axioms nearGrow
#print axioms activeRead
#print axioms oneSlot
#print axioms shiftSum
#print axioms indexed
#print axioms plainCount
#print axioms twiceDist
#print axioms sumNear
end SatReview.Gen.Names

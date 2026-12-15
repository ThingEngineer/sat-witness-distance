import Deviation
namespace SatReview.Gen

def hit (k i : Nat) := bit (decide (i = k))
def uses (k : Nat) : Signals → Nat
  | [] => 0
  | x :: xs => hit k x.id + uses k xs
def chargeRow (k : Nat) (c : Row) :=
  hit k c.x.id + hit k c.y.id + hit k c.z.id
def occ (k : Nat) : Rows → Nat
  | [] => 0
  | c :: cs => chargeRow k c + occ k cs

theorem occJoin (k : Nat) (xs ys : Rows) :
    occ k (xs ++ ys) = occ k xs + occ k ys := by
  induction xs with
  | nil => exact (Nat.zero_add _).symm
  | cons c cs ih => rw [List.cons_append,occ,occ,ih,← Nat.add_assoc _ (occ k cs)]

-- Counting a label that is not the anchor. A credit of c per output
-- covers its later use by a parent or an XNOR interface.
def rate (s : Bool) := if s then 6 else 4
def paid (k i : Nat) := if k < i then 14 else 0

theorem noHit (k i : Nat) (h : i ≠ k) : hit k i = 0 := by
  unfold hit
  rw [decide_eq_false h]
  rfl

theorem yesHit (k : Nat) : hit k k = 1 := by
  unfold hit
  rw [decide_eq_true rfl]
  rfl

theorem paidStep (k i : Nat) : paid k (i+1) = 14*hit k i + paid k i := by
  unfold paid
  cases Nat.lt_or_ge k i with
  | inl lt =>
    have ne : i ≠ k := fun e => Nat.lt_irrefl _ (e ▸ lt)
    rw [if_pos lt,if_pos (Nat.lt_trans lt (Nat.lt_succ_self _)),noHit k i ne]

  | inr ge =>
    rw [if_neg (fun l => Nat.not_le_of_gt l ge)]
    cases Nat.lt_or_ge i k with
    | inl lt =>
      have ne : i ≠ k := fun e => Nat.lt_irrefl _ (e ▸ lt)
      rw [if_neg (fun l => Nat.not_le_of_gt l lt),noHit k i ne]

    | inr le =>
      have e := Nat.le_antisymm le ge
      cases e
      rw [if_pos (Nat.lt_succ_self _),yesHit]


theorem plusCancel {a b c : Nat} (h : c+a ≤ c+b) : a ≤ b := by
  cases Nat.lt_or_ge b a with
  | inl lt => exact False.elim (Nat.not_le_of_gt (Nat.add_lt_add_left lt c) h)
  | inr ge => exact ge

theorem payJoin (x y u v a b c : Nat)
    (left : x+a ≤ u+b) (right : y+b ≤ v+c) : x+y+a ≤ u+v+c := by
  have h := Nat.add_le_add left right
  rw [swapPair x a y b,swapPair u b v c,Nat.add_comm a b,
      ← Nat.add_assoc _ b a,← Nat.add_assoc _ b c,
      Nat.add_comm (x+y) b,Nat.add_comm (u+v) b,Nat.add_assoc b,Nat.add_assoc b] at h
  exact plusCancel h

theorem paySerial (x y u v w a b c : Nat)
    (left : x+v+a ≤ u+b) (right : y+w+b ≤ v+c) : x+y+w+a ≤ u+c := by
  have h := payJoin _ _ _ _ _ _ _ left right
  rw [Nat.add_assoc x v,Nat.add_comm v (y+w),← Nat.add_assoc x,
      ← Nat.add_assoc x y w,Nat.add_comm (x+y+w) v,Nat.add_comm u v,
      Nat.add_assoc v,Nat.add_assoc v] at h
  exact plusCancel h

theorem incidenceFee (k i : Nat) (nz : 0 < k) :
    occ k (special i).rows = 2*hit k i := by
  have h : occ k (special i).rows = hit k i + hit k i + hit k 0 + 0 := rfl
  rw [h,noHit k 0 (fun e => Nat.lt_irrefl _ (e ▸ nz)),Nat.add_zero,
      Nat.mul_comm,Nat.mul_succ,Nat.mul_one]

theorem coupleFee (k i : Nat) (x y : Aux) (s : Bool) (nz : 0 < k) :
    occ k (couple s x y i).rows =
      rate s * (hit k x.id + hit k y.id) + 8 * hit k i := by
  have z := noHit k 0 (fun e => Nat.lt_irrefl _ (e ▸ nz))
  let add3 := fun a b c : Nat => a+b+c
  let total := fun a b c z tail : Nat =>
    add3 c c z + (add3 a b c + (add3 a b c + (add3 a z c + (add3 a z c +
    (add3 b z c + (add3 b z c + tail))))))
  have costF : occ k (couple false x y i).rows =
      total (hit k x.id) (hit k y.id) (hit k i) (hit k 0) 0 := rfl
  have costT : occ k (couple true x y i).rows =
      total (hit k x.id) (hit k y.id) (hit k i) (hit k 0)
        (add3 (hit k x.id) (hit k y.id) (hit k 0) +
         (add3 (hit k x.id) (hit k y.id) (hit k 0) + 0)) := rfl
  cases s <;> first | rw [costF,z] | rw [costT,z]
  all_goals
    unfold hit
    cases decide (x.id = k) <;> cases decide (y.id = k) <;> cases decide (i = k) <;> rfl

#print axioms occJoin
#print axioms noHit
#print axioms yesHit
#print axioms paidStep
#print axioms plusCancel
#print axioms payJoin
#print axioms paySerial
#print axioms incidenceFee
#print axioms coupleFee
end SatReview.Gen


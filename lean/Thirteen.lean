import SixRecord
namespace SatReview.Gen.Hist
open Names
def terminal (d : Input) (k : Nat) := uses k (record d).value ≠ 0
def byId (k : Nat) (w : Wire) := hit k w.id
def copies (d : Input) (k : Nat) := weigh (byId k) (owners d)

theorem outputHit (ts : Signals) (j : Nat) (h : j < ts.length) :
    uses (ts.getD j root).id ts ≠ 0 := by
  induction ts generalizing j with
  | nil => exact False.elim (Nat.not_lt_zero _ h)
  | cons x xs ih =>
    cases j with
    | zero =>
      have a : uses x.id (x::xs) ≠ 0 := by
        rw [uses,yesHit]
        exact Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 0) (Nat.le_add_right 1 _)) |>.symm
      exact a
    | succ j =>
      have a := ih j (Nat.lt_of_succ_lt_succ h)
      intro e
      rw [uses] at e
      exact a (Nat.eq_zero_of_le_zero (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq e)))

theorem doubleRows (k : Nat) (rs : Rows) : bill (byId k) rs = 2*occ k rs := by
  induction rs with
  | nil => rfl
  | cons c cs ih =>
    rw [billStep,ih,occ,Nat.mul_add 2 (chargeRow k c)]
    rfl

theorem spareHits (k : Nat) (ts : Signals) (pos : 0 < k) :
    weigh (byId k) (spares ts) = uses k ts := by
  have a (xs : Signals) (ys : Bus) :
      weigh (byId k) (xs.map liftA ++ ys) = uses k xs + weigh (byId k) ys := by
    induction xs with
    | nil => exact (Nat.zero_add _).symm
    | cons x xs ih =>
      rw [List.map,List.cons_append,weigh,ih,uses,Nat.add_assoc]
      rfl
  unfold spares
  rw [a]
  cases odd ts with
  | true => rfl
  | false =>
    have h : byId k R = 0 := noHit k 0 (Nat.ne_of_lt pos)
    exact congrArg (fun n => uses k ts + n) h

theorem thirteen (d : Input) (k : Nat) (h : terminal d k) : copies d k = 13 := by
  have e := sixRecord d k h
  unfold copies owners
  rw [weighSlots,doubleRows,spareHits k _ (Nat.lt_of_lt_of_le (rankScope d).right e.left),
    e.right.right.left,e.right.right.right]

theorem spareTag {k : Nat} {ts : Signals} {S : Zone}
    (h : sees S (spares ts)) (nz : uses k ts ≠ 0) : S k false := by
  have go (xs : Signals) (ys : Bus) (ha : sees S (xs.map liftA ++ ys))
      (e : uses k xs ≠ 0) : S k false := by
    induction xs with
    | nil => exact False.elim (e rfl)
    | cons x xs ih =>
      cases decEq x.id k with
      | isTrue eq => rw [← eq];exact ha.left
      | isFalse no =>
        rw [uses,noHit _ _ no,Nat.zero_add] at e
        exact ih ha.right e
  exact go ts _ h nz

theorem terminalTag (d : Input) (k : Nat) (h : terminal d k)
    (j : Nat) (lt : j < (owners d).length) (e : ((owners d).getD j R).id = k) :
    ((owners d).getD j R).plain = false := by
  cases globalLayout d with
  | intro u hu =>
    have q := spareTag (ts:=(record d).value) (S:=Under (localName u (cutoff d)) (record d).next)
      hu.spare h
    have t := (getTag hu.names j lt).right
    rw [e] at t
    exact t.symm.trans q.right.left

#print axioms outputHit
#print axioms doubleRows
#print axioms spareHits
#print axioms thirteen
#print axioms spareTag
#print axioms terminalTag
end SatReview.Gen.Hist

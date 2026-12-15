import FanBase
namespace SatReview.Gen

theorem occNil (k : Nat) (rs : Rows) : occ k (rs ++ []) = occ k rs := by
  rw [occJoin,occ,Nat.add_zero]

theorem inParallel (x y u v w z a b c : Nat)
    (l : x+u+a ≤ w+b) (r : y+v+b ≤ z+c) :
    x+y+(u+v)+a ≤ w+z+c := by
  rw [swapPair]
  exact payJoin _ _ _ _ _ _ _ l r

theorem pairPay (k i : Nat) (s : Bool) (x y : Aux) (nz : 0 < k) :
    occ k (couple s x y i).rows + rate s * hit k i + paid k i ≤
      rate s * (hit k x.id + hit k y.id) + paid k (i+1) := by
  rw [coupleFee k i x y s nz,paidStep,Nat.add_assoc _ (8*hit k i),Nat.add_assoc,
      ← Rank.addProduct]
  apply Nat.add_le_add_left
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_right
  cases s <;> decide

theorem levelPay (k i : Nat) (s : Bool) (t : Nat) (xs : Signals)
    (nz : 0 < k) (size : xs.length = t+t) :
    let p := level s xs i
    occ k p.rows + rate s * uses k p.value + paid k i ≤
      rate s * uses k xs + paid k p.next := by
  induction t generalizing xs i with
  | zero =>
    cases xs with
    | nil => exact Nat.le_refl _
    | cons _ _ => cases size
  | succ t ih =>
    rw [Nat.succ_add,Nat.add_succ] at size
    cases xs with
    | nil => cases size
    | cons x xs =>
      cases xs with
      | nil => cases size
      | cons y xs =>
        let q := level s xs (i+1)
        have h := inParallel _ _ _ _ _ _ _ _ _ (pairPay k i s x y nz)
          (ih _ xs (Nat.succ.inj (Nat.succ.inj size)))
        have join : occ k ((couple s x y i).rows ++ (q.rows ++ [])) +
            rate s * uses k (aux i :: q.value) + paid k i ≤
            rate s * uses k (x :: y :: xs) + paid k q.next := by
          rw [occJoin,occNil,uses,uses,uses,
              ← Nat.add_assoc (hit k x.id),Nat.mul_add,Nat.mul_add (rate s) (_+_) (uses k xs)]
          exact h
        cases s <;> exact join

theorem layersPay (k i : Nat) (s : Bool) (r t : Nat) (xs : Signals)
    (nz : 0 < k) (pos : 0 < i) (earlyIn : early xs i) (size : xs.length = t*2^r) :
    let p := levels s xs r i
    occ k p.rows + rate s * uses k p.value + paid k i ≤
      rate s * uses k xs + paid k p.next := by
  induction r generalizing t with
  | zero =>
    have z := Nat.zero_add (rate s * uses k xs)
    exact Nat.add_le_add_right (Nat.le_of_eq z) _
  | succ r ih =>
    have en : xs.length = (t+t)*2^r := by
      rw [size,Nat.pow_succ,Nat.mul_comm (2^r) 2,← Rank.reassoc,
          Nat.mul_succ t 1,Nat.mul_one]
    let p := levels s xs r i
    let q := level s p.value p.next
    have len := (levelsLaw s r (t+t) xs i pos earlyIn en).left
    have h := paySerial _ _ _ _ _ _ _ _ (ih _ en) (levelPay k p.next s t p.value nz len)
    have f : occ k (p.rows ++ q.rows) + rate s * uses k q.value + paid k i ≤
        rate s * uses k xs + paid k q.next := by rw [occJoin]; exact h
    exact f

theorem treePay (k i : Nat) (s : Bool) (r : Nat) (xs : Signals)
    (nz : 0 < k) (pos : 0 < i) (earlyIn : early xs i) (size : xs.length = 2^r) :
    let p := tree r s xs i
    occ k p.rows + rate s * hit k p.value.id + paid k i ≤
      rate s * uses k xs + paid k p.next := by
  have len : xs.length = 1*2^r := by rw [Nat.one_mul]; exact size
  let q := levels s xs r i
  have eq : uses k q.value = hit k (q.value.getD 0 (inv root)).id := by
    have one := (levelsLaw s r 1 xs i pos earlyIn len).left
    have e : q.value = [q.value.getD 0 (inv root)] := singletonOut _ one
    exact congrArg (uses k) e
  have h : occ k (q.rows ++ []) + rate s * hit k (q.value.getD 0 (inv root)).id + paid k i ≤
      rate s * uses k xs + paid k q.next := by
    rw [occNil,← eq]
    exact layersPay k i s r 1 xs nz pos earlyIn len
  exact h

#print axioms occNil
#print axioms inParallel
#print axioms pairPay
#print axioms levelPay
#print axioms layersPay
#print axioms treePay
end SatReview.Gen


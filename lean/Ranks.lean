import Encoding

/- Section 3. Represent a rank by a block coordinate or an untouched tail
   coordinate. The packing proofs characterize quotient and remainder
   without depending on the implementation of machine division. -/
namespace SatReview.Rank
variable {q b t T : Nat}

inductive Slot (q b t : Nat) where
  | full : Fin q → Fin b → Slot q b t
  | tail : Fin t → Slot q b t

def pack : Slot q b t → Nat
  | .full i j => b*i.val + j.val
  | .tail j => b*q + j.val

theorem blockLt {i j : Nat} (hi : i < q) (hj : j < b) : b*i+j < b*q := by
  have h := Nat.mul_le_mul_left b hi
  rw [Nat.mul_succ] at h
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) h

theorem packBound (x : Slot q b t) : pack x < b*q+t := by
  cases x with
  | full i j => exact Nat.lt_of_lt_of_le (blockLt i.isLt j.isLt) (Nat.le_add_right _ _)
  | tail j => exact Nat.add_lt_add_left j.isLt _

theorem cancelLt {a u v : Nat} (h : a+u < a+v) : u < v := by
  cases Nat.lt_or_ge u v with
  | inl p => exact p
  | inr p => exact False.elim (Nat.not_le_of_gt h (Nat.add_le_add_left p a))

theorem cancelEq {a u v : Nat} (h : a+u = a+v) : u = v := by
  have le {x y : Nat} (e : a+x = a+y) : x ≤ y := by
    cases Nat.lt_or_ge y x with
    | inr p => exact p
    | inl p =>
      have bad := Nat.add_lt_add_left p a
      rw [e] at bad
      exact False.elim (Nat.lt_irrefl _ bad)
  exact Nat.le_antisymm (le h) (le h.symm)

theorem packInjective (x y : Slot q b t) (e : pack x = pack y) : x = y := by
  have upper {i k : Nat} (j l : Fin b)
      (h : b*i+j.val = b*k+l.val) : i ≤ k := by
    cases Nat.lt_or_ge k i with
    | inr p => exact p
    | inl p =>
      have lt := blockLt p l.isLt
      rw [← h] at lt
      exact False.elim (Nat.not_le_of_gt lt (Nat.le_add_right _ _))
  cases x with
  | full i j =>
    cases y with
    | full k l =>
      have ik := indexEq i k (Nat.le_antisymm (upper j l e) (upper l j e.symm))
      cases ik
      rw [pack, pack] at e
      rw [indexEq j l (cancelEq e)]
    | tail k =>
      have lt : pack (Slot.full (t:=t) i j) < b*q := blockLt i.isLt j.isLt
      rw [e] at lt
      exact False.elim (Nat.not_le_of_gt lt (Nat.le_add_right _ _))
  | tail j =>
    cases y with
    | full i l =>
      have lt : pack (Slot.full (t:=t) i l) < b*q := blockLt i.isLt l.isLt
      rw [← e] at lt
      exact False.elim (Nat.not_le_of_gt lt (Nat.le_add_right _ _))
    | tail k =>
      rw [pack, pack] at e
      rw [indexEq j k (cancelEq e)]

theorem splitFull (j : Nat) (h : j < b*q) :
    ∃ i : Fin q, ∃ r : Fin b, b*i.val+r.val = j := by
  induction q with
  | zero => exact False.elim (Nat.not_lt_zero j h)
  | succ q ih =>
    cases Nat.lt_or_ge j (b*q) with
    | inl p =>
      cases ih p with
      | intro i hi => exact ⟨⟨i.val,Nat.lt_succ_of_le (Nat.le_of_lt i.isLt)⟩,hi⟩
    | inr p =>
      cases Nat.le.dest p with
      | intro r hr =>
        rw [← hr,Nat.mul_succ] at h
        exact ⟨⟨q,Nat.lt_succ_self q⟩,⟨r,cancelLt h⟩,hr⟩

theorem packOnto (j : Nat) (h : j < b*q+t) : ∃ x : Slot q b t, pack x = j := by
  cases Nat.lt_or_ge j (b*q) with
  | inl p =>
    cases splitFull j p with
    | intro i hi =>
      cases hi with
      | intro r hr => exact ⟨.full i r,hr⟩
  | inr p =>
    cases Nat.le.dest p with
    | intro r hr =>
      rw [← hr] at h
      exact ⟨.tail ⟨r,cancelLt h⟩,hr⟩

def liftSlot (g : Fin b → Fin T) : Slot q b t → Slot q T t
  | .full i j => .full i (g j)
  | .tail j => .tail j

def retained (g : Fin b → Fin T) : Slot q T t → Prop
  | .full _ j => ∃ k, g k = j
  | .tail _ => True

theorem liftInjective (g : Fin b → Fin T) (inj : ∀ i j, g i = g j → i = j)
    (x y : Slot q b t) (e : liftSlot g x = liftSlot g y) : x = y := by
  cases x with
  | full i j =>
    cases y with
    | tail k => cases e
    | full k l =>
      have p := Slot.full.inj e
      rw [p.left, inj j l p.right]
  | tail j =>
    cases y with
    | full i l => cases e
    | tail k => cases e; rfl

theorem liftCovers (g : Fin b → Fin T) (x : Slot q T t) (hx : retained g x) :
    ∃ y : Slot q b t, liftSlot g y = x := by
  cases x with
  | tail j => exact ⟨.tail j,rfl⟩
  | full i j =>
    cases hx with
    | intro k e => exact ⟨.full i k,congrArg (Slot.full i) e⟩

theorem survival (g : Fin b → Fin T) (good : Nat → Prop)
    (preserve : (∃ j, j < T*q+t ∧ good j) →
      ∃ x : Slot q T t, good (pack x) ∧ retained g x) :
    (∃ y : Slot q b t, good (pack (liftSlot g y))) ↔ (∃ j, j < T*q+t ∧ good j) := by
  constructor
  · intro h
    cases h with
    | intro y hy => exact ⟨_,packBound (liftSlot g y),hy⟩
  · intro h
    cases preserve h with
    | intro x hx =>
      cases liftCovers g x hx.right with
      | intro y ey => exact ⟨y,ey.symm ▸ hx.left⟩

theorem subtractPrefix (a b : Nat) : a+b-a = b := by
  induction a with
  | zero => rw [Nat.zero_add, Nat.sub_zero]
  | succ a ih => rw [Nat.succ_add, Nat.succ_sub_succ_eq_sub, ih]

theorem addProduct (a b c : Nat) : (a+b)*c = a*c+b*c := by
  rw [Nat.mul_comm (a+b), Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

theorem reassoc (a b c : Nat) : (a*b)*c = a*(b*c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, Nat.mul_succ b, Nat.mul_add, ih]

theorem exactLoss (hb : b ≤ T) (q t : Nat) :
    T*q+t - (b*q+t) = (T-b)*q := by
  cases Nat.le.dest hb with
  | intro d hd =>
    rw [← hd, subtractPrefix, addProduct, Nat.add_assoc, Nat.add_comm (d*q) t,
        ← Nat.add_assoc, subtractPrefix]

-- Cross-multiplied K−K' ≥ (T−b)K/(2T). The proof also allows b = 0.
theorem shrinkage (hb : b ≤ T) (ht : t < T) (hk : T+T ≤ T*q+t) :
    (T-b)*(T*q+t) ≤ (T+T)*(T*q+t - (b*q+t)) := by
  have tail : t ≤ T*q := by
    cases q with
    | zero =>
      rw [Nat.mul_zero, Nat.zero_add] at hk
      exact False.elim (Nat.not_le_of_gt ht (Nat.le_trans (Nat.le_add_right _ _) hk))
    | succ q =>
      rw [Nat.mul_succ]
      exact Nat.le_trans (Nat.le_of_lt ht) (Nat.le_add_left _ _)
  have h := Nat.mul_le_mul_left (T-b) (Nat.add_le_add_left tail (T*q))
  rw [exactLoss hb]
  rw [← addProduct, ← reassoc, Nat.mul_comm (T-b) (T+T), reassoc] at h
  exact h

#print axioms subtractPrefix
#print axioms addProduct
#print axioms reassoc
#print axioms exactLoss
#print axioms shrinkage
#print axioms blockLt
#print axioms packBound
#print axioms cancelLt
#print axioms cancelEq
#print axioms packInjective
#print axioms splitFull
#print axioms packOnto
#print axioms liftInjective
#print axioms liftCovers
#print axioms survival
end SatReview.Rank

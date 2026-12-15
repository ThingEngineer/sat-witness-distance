import RelativeProduct
namespace SatReview.Gen.Hist
open Names
variable {t p i : Nat} {a : Env} {xs : Signals} {d : Input}

def carries (a : Env) (xs : Signals) (t : Nat) :=
  ∀ j, j < xs.length → active a (xs.getD j root) = digit t j

theorem takeCarries (h : carries a xs t) (l : p ≤ xs.length) :
    carries a (xs.take p) t := by
  intro j hj
  rw [takeLen _ _ l] at hj
  rw [takeAt xs hj]
  exact h _ (Nat.lt_of_lt_of_le hj l)

theorem dropCarries (h : carries a xs t) (p : Nat) :
    carries a (xs.drop p) (t/2^p) := by
  have len (k : Nat) (ys : Signals) (j : Nat) (l : j < (ys.drop k).length) :
      k+j < ys.length := by
    induction k generalizing ys with
    | zero => rw [Nat.zero_add]; exact l
    | succ k ih =>
      cases ys with
      | nil => exact False.elim (Nat.not_lt_zero _ l)
      | cons _ ys =>
        rw [Nat.succ_add]
        exact Nat.succ_lt_succ (ih ys l)
  intro j hj
  have g := highDigit p (t/2^p) (t%2^p) j (Nat.mod_lt _ (powPos p))
  rw [asGrid] at g
  rw [dropAt,h _ (len _ _ _ hj),g]

theorem carriesAddress (h : carries a xs t) :
    address a xs = t%2^xs.length := by
  have e := addrBits a xs
  apply digitsInject _ _ xs.length
  · intro j hj
    rw [← e.right j hj,h j hj,modDigit _ _ _ hj]
  · rw [shiftSmall _ _ e.left,shiftSmall _ _ (Nat.mod_lt _ (powPos _))]

theorem busCarries (o : LayoutOK d) (t : Nat) :
    carries (evenScore d t) (addressBus d) t := by
  intro j hj
  rw [busSize] at hj
  have h : (addressBus d).getD j root = aux (cutoff d+j) :=
    (conversionIndex _ _ _).right _ hj
  rw [h,activeRead,evenRoot o,evenConverted o _ _ hj]
  cases digit t j <;> rfl

theorem productIndex {m n j : Nat} (l : j < m*n) :
    j/n < m ∧ j%n < n ∧ j/n*n+j%n = j := by
  have p : 0 < n := by
    cases n with
    | zero => exact False.elim (Nat.not_lt_zero _ l)
    | succ n => exact Nat.zero_lt_succ _
  exact ⟨earlyQuot p (by rw [Nat.mul_comm]; exact l),Nat.mod_lt _ p,
    by rw [Nat.mul_comm,Nat.add_comm,qrDecomp]⟩

#print axioms takeCarries
#print axioms dropCarries
#print axioms carriesAddress
#print axioms busCarries
#print axioms productIndex
end SatReview.Gen.Hist

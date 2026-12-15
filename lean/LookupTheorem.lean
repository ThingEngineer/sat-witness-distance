import Lookup
namespace SatReview.Gen

-- Little-endian low r bits of the input bus, using the same fallback
-- wire as the circuit. This avoids a promise about a predecoded address.
def addrNum (a : Env) (p : Constants) : Nat → Bus → Nat
  | 0, _ => 0
  | r+1, xs => bit (readW a (xs.getD 0 p.zero)) + 2 * addrNum a p r (xs.drop 1)

theorem lowParts (b : Bool) (n : Nat) :
    (bit b + 2*n)/2 = n ∧ digit (bit b + 2*n) 0 = b := by
  let v := bit b + 2*n
  have small : bit b < 2 := by cases b <;> decide
  have lt : v%2 < 2 := Nat.mod_lt _ (Nat.zero_lt_succ 1)
  have h : 2*(v/2)+v%2 = 2*n+bit b := by
    rw [Nat.add_comm,qrDecomp,Nat.add_comm]
  have le {x y j k : Nat} (hk : k < 2) (eq : 2*x+j = 2*y+k) : x ≤ y := by
    cases Nat.lt_or_ge y x with
    | inr p => exact p
    | inl p =>
      have t := Rank.blockLt p hk
      rw [← eq] at t
      exact False.elim (Nat.not_le_of_gt t (Nat.le_add_right _ _))
  have q := Nat.le_antisymm (le small h) (le lt h.symm)
  rw [q] at h
  have m := Rank.cancelEq h
  have e : digit v 0 = (v%2 == 1) := rfl
  rw [m] at e
  refine ⟨q,?_⟩
  exact e.trans (by cases b <;> rfl)

theorem addrEncoding (a : Env) (p : Constants) (r : Nat) (xs : Bus) :
    addrNum a p r xs < 2^r ∧ encodesAt a p xs r (addrNum a p r xs) := by
  induction r generalizing xs with
  | zero => exact ⟨Nat.zero_lt_succ 0,fun j hj => False.elim (Nat.not_lt_zero j hj)⟩
  | succ r ih =>
    have q := ih (xs.drop 1)
    have u := lowParts (readW a (xs.getD 0 p.zero)) (addrNum a p r (xs.drop 1))
    constructor
    · rw [Nat.pow_succ,Nat.mul_succ,Nat.mul_one]
      exact shiftBound _ _ q.left _
    · intro j hj
      cases j with
      | zero => exact u.right.symm
      | succ j =>
        unfold digit
        rw [addrNum,shiftSplit,u.left]
        have t := q.right j (Nat.lt_of_succ_lt_succ hj)
        cases xs with
        | nil => exact t
        | cons x xs => exact t

theorem addrUnsigned (a : Env) (p : Constants) (xs : Bus) :
    addrNum a p xs.length xs = unsigned a xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    exact congrArg (fun n => bit (readW a x) + 2*n) ih

-- The input prefix is arbitrary. Extension and uniqueness concern
-- exactly the allocated interval. Wires beyond next remain unconstrained.
theorem lookupCorrespondence (p : Constants) (addr : Bus) (r i : Nat) (d : List Nat)
    (pos : 0 < i) (w : wired p addr r i) (a : Env) :
    let b := lookup p r addr d i
    let t := addrNum a p r addr
    ∃ v, preserve a v i ∧ valid v b.rows ∧
      (∀ u, preserve a u i → valid u b.rows → preserve v u b.next) ∧
      b.value.length = r ∧ encodesAt v p b.value r (d.getD t 0) ∧
      (d.getD t 0 < 2^r → unsigned v b.value = d.getD t 0) := by
  let b := lookup p r addr d i
  let t := addrNum a p r addr
  have e := addrEncoding a p r addr
  cases lookupExtend p addr r i t d pos w a e.left e.right with
  | intro v hv =>
    have result := lookupResult p addr r i t d pos v e.left
      (moveAddress p addr r i t a v w hv.left e.right) hv.right
    refine ⟨v,hv.left,hv.right,?_,result.left,result.right,?_⟩
    · intro u hp hu
      exact lookupUnique p addr r i d pos w v u hv.right hu
        (fun k hk => (hp k hk).trans (hv.left k hk).symm)
    · intro sm
      have q := addrEncoding v p r b.value
      have eq := addressUnique p b.value r _ _ v q.left sm q.right result.right
      have l : b.value.length = r := result.left
      have h := addrUnsigned v p b.value
      rw [l] at h
      exact h.symm.trans eq

#print axioms lowParts
#print axioms addrEncoding
#print axioms addrUnsigned
#print axioms lookupCorrespondence
end SatReview.Gen


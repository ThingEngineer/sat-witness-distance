import Arithmetic
namespace SatReview.Gen

theorem swapPair (a b c d : Nat) : a+b+(c+d) = a+c+(b+d) := by
  rw [Nat.add_assoc,Nat.add_left_comm b c,Nat.add_assoc a c]

theorem oppositeBit (a : Env) (x : Wire) :
    bit (readW a (flipIf x false)) + bit (readW a (flipIf x true)) = 1 := by
  rw [readFlip,readFlip]
  cases readW a x <;> rfl

theorem complementWord (p : Constants) (a : Env) (y : Bus) (w : Nat) :
    1 + (prefixSum p a y false w + prefixSum p a y true w) = 2^w := by
  induction w with
  | zero => rfl
  | succ w ih =>
    rw [prefixSum,prefixSum,swapPair,← Nat.mul_add,oppositeBit,Nat.mul_one,
        ← Nat.add_assoc,ih,Nat.pow_succ,Nat.mul_succ,Nat.mul_one]

theorem revBound (a : Env) (xs : Bus) : unsigned a xs.reverse < 2^xs.length := by
  induction xs with
  | nil => exact Nat.zero_lt_succ 0
  | cons x xs ih =>
    rw [revHead,List.length_cons,Nat.pow_succ,Nat.mul_succ,Nat.mul_one]
    have hb : bit (readW a x) ≤ 1 := by cases readW a x <;> decide
    have h := Nat.mul_le_mul_left (2^xs.length) hb
    rw [Nat.mul_one] at h
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right ih _) (Nat.add_le_add_left h _)

theorem resultBound (p : Constants) (a : Env) (x y : Bus) (sub : Bool) (w i : Nat) :
    unsigned a (plus p w x y sub i).value.fst < 2^w := by
  have h := revBound a (ripple p x y sub w i).value.fst
  rw [rippleSize] at h
  exact h

theorem subBalance (p : Constants) (a : Env) (x y : Bus) (w i : Nat)
    (one : readW a p.one = true) (ok : valid a (plus p w x y true i).rows) :
    unsigned a (plus p w x y true i).value.fst +
       2^w * bit (readW a (plus p w x y true i).value.snd) + prefixSum p a y false w =
    prefixSum p a x false w + 2^w := by
  have h := wordSum p a x y true w i ok
  rw [h,if_pos rfl,one]
  rw [Nat.add_comm (bit true),Nat.add_assoc,Nat.add_assoc,
      Nat.add_comm (prefixSum p a y true w)]
  exact congrArg (fun v => prefixSum p a x false w + v) (complementWord p a y w)

theorem carryTest (z x y base : Nat) (b : Bool) (lt : z < base)
    (eq : z+base*bit b+y = x+base) :
    (b = true ↔ y ≤ x) ∧ (b = true → y+z = x) := by
  cases b with
  | true =>
    have u : z+base+y = x+base := by
      have e : bit true = 1 := rfl
      rw [e,Nat.mul_one] at eq
      exact eq
    rw [Nat.add_right_comm z base y,Nat.add_comm z y,Nat.add_comm (y+z) base,
        Nat.add_comm x base] at u
    have v := Rank.cancelEq u
    exact ⟨⟨fun _ => Nat.le.intro v,fun _ => rfl⟩,fun _ => v⟩
  | false =>
    have u : z+y = x+base := eq
    have l := Nat.add_lt_add_right lt y
    rw [u,Nat.add_comm x base] at l
    exact ⟨⟨(fun h => by cases h),fun h => False.elim (Nat.not_le_of_gt (Rank.cancelLt l) h)⟩,
           fun h => by cases h⟩

theorem compareCorrect (p : Constants) (a : Env) (x y : Bus) (w i : Nat)
    (one : readW a p.one = true) (ok : valid a (plus p w x y true i).rows) :
    (readW a (plus p w x y true i).value.snd = true ↔
      prefixSum p a y false w ≤ prefixSum p a x false w) ∧
    (readW a (plus p w x y true i).value.snd = true →
      prefixSum p a y false w + unsigned a (plus p w x y true i).value.fst =
        prefixSum p a x false w) :=
  carryTest _ _ _ _ _ (resultBound p a x y true w i) (subBalance p a x y w i one ok)

#print axioms swapPair
#print axioms oppositeBit
#print axioms complementWord
#print axioms revBound
#print axioms resultBound
#print axioms subBalance
#print axioms carryTest
#print axioms compareCorrect
end SatReview.Gen


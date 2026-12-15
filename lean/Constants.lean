import Division
namespace SatReview.Gen

theorem qrDecomp (x y : Nat) : x%y + y*(x/y) = x := by
  induction x, y using Nat.div.inductionOn with
  | base x y h =>
    rw [Nat.mod_eq,Nat.div_eq,if_neg h,if_neg h,Nat.mul_zero,Nat.add_zero]
  | ind x y h ih =>
    rw [Nat.mod_eq,Nat.div_eq,if_pos h,if_pos h,Nat.mul_succ,← Nat.add_assoc,ih]
    cases Nat.le.dest h.right with
    | intro d hd =>
      rw [← hd,Rank.subtractPrefix,Nat.add_comm]

theorem shiftSplit (x w : Nat) : x >>> (w+1) = (x/2) >>> w := by
  induction w with
  | zero => rfl
  | succ w ih =>
    exact congrArg (fun n => n / 2) ih

theorem shiftSmall (w x : Nat) (h : x < 2^w) : x >>> w = 0 := by
  induction w generalizing x with
  | zero => exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)
  | succ w ih =>
    rw [shiftSplit]
    apply ih
    rw [Nat.pow_succ,Nat.mul_comm _ 2] at h
    cases Nat.lt_or_ge (x/2) (2^w) with
    | inl p => exact p
    | inr p =>
      have l := Nat.le_trans (Nat.mul_le_mul_left 2 p) (Nat.le_add_left _ (x%2))
      rw [qrDecomp] at l
      exact False.elim (Nat.not_le_of_gt h l)

def constWire (p : Constants) (v j : Nat) := if digit v j then p.one else p.zero

theorem readConst (p : Constants) (a : Env) (v j : Nat)
    (zero : readW a p.zero = false) (one : readW a p.one = true) :
    bit (readW a (constWire p v j)) = (v >>> j)%2 := by
  have small := Nat.mod_lt (v >>> j) (Nat.zero_lt_succ 1)
  unfold constWire digit
  cases e : (v >>> j)%2 with
  | zero =>
    have h : readW a p.zero = false := zero
    exact congrArg bit h
  | succ n =>
    rw [e] at small
    have h : n = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Nat.lt_of_succ_lt_succ small))
    rw [h]
    exact congrArg bit one

theorem fillNumber (p : Constants) (a : Env) (v w : Nat) (tail : List Nat)
    (zero : readW a p.zero = false) (one : readW a p.one = true)
    (top : unsigned a (tail.map (constWire p v)) = v >>> w) :
    unsigned a ((List.range.loop w tail).map (constWire p v)) = v := by
  induction w generalizing tail with
  | zero => exact top
  | succ w ih =>
    apply ih (w :: tail)
    have h : unsigned a ((w :: tail).map (constWire p v)) =
        bit (readW a (constWire p v w)) + 2*unsigned a (tail.map (constWire p v)) := rfl
    rw [h,top,readConst p a v w zero one]
    exact qrDecomp _ _

theorem numberValue (p : Constants) (a : Env) (v w : Nat)
    (zero : readW a p.zero = false) (one : readW a p.one = true) (h : v < 2^w) :
    unsigned a (number p w v) = v :=
  fillNumber p a v w [] zero one (shiftSmall w v h).symm

theorem numberSize (p : Constants) (w v : Nat) : (number p w v).length = w := by
  have h (k : Nat) (tail : List Nat) :
      ((List.range.loop k tail).map (constWire p v)).length = k+tail.length := by
    induction k generalizing tail with
    | zero =>
      induction tail with
      | nil => rfl
      | cons x xs ih =>
        rw [Nat.zero_add] at ih
        rw [Nat.zero_add,List.length_cons]
        exact congrArg Nat.succ ih
    | succ k ih =>
      rw [List.range.loop,ih,List.length_cons,Nat.succ_add,Nat.add_succ]
  exact h w []

theorem readyFromPins (p : Constants) (a : Env) (w b : Nat)
    (zero : readW a p.zero = false) (one : readW a p.one = true)
    (hb : 0 < b) (fitB : 2*b ≤ 2^w) : Ready p a w b := by
  have small : b < 2^w := by
    have h := Nat.add_lt_add_left hb b
    rw [Nat.add_zero] at h
    rw [Nat.mul_comm 2 b,Nat.mul_succ,Nat.mul_one] at fitB
    exact Nat.lt_of_lt_of_le h fitB
  exact ⟨one,hb,fitB,
    (sameWidth p a _ w (numberSize p w b)).trans (numberValue p a b w zero one small),
    numberValue p a 0 w zero one (Nat.lt_trans hb small),numberSize p w 0⟩

#print axioms qrDecomp
#print axioms shiftSplit
#print axioms shiftSmall
#print axioms readConst
#print axioms fillNumber
#print axioms numberValue
#print axioms numberSize
#print axioms readyFromPins
end SatReview.Gen


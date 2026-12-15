import Extension
namespace SatReview.Gen

def unsigned (a : Env) : Bus → Nat
  | [] => 0
  | w :: ws => bit (readW a w) + 2*unsigned a ws

def prefixSum (p : Constants) (a : Env) (x : Bus) (sub : Bool) : Nat → Nat
  | 0 => 0
  | j+1 => prefixSum p a x sub j + 2^j * bit (readW a (flipIf (x.getD j p.zero) sub))

theorem revPush (a : Env) (xs ys : Bus) :
    unsigned a (List.reverseAux xs ys) = unsigned a xs.reverse + 2^xs.length * unsigned a ys := by
  induction xs generalizing ys with
  | nil =>
    have one : 2^List.length ([] : Bus) = 1 := rfl
    rw [one,Nat.one_mul]
    exact (Nat.zero_add _).symm
  | cons x xs ih =>
    have h (zs : Bus) : unsigned a (List.reverseAux (x :: xs) zs) =
        unsigned a xs.reverse + 2^xs.length * unsigned a (x :: zs) :=
      ih (x :: zs)
    unfold List.reverse
    rw [h,h,unsigned,unsigned,unsigned,Nat.mul_zero,Nat.add_zero,List.length_cons,
        Nat.pow_succ,Nat.mul_add,← Rank.reassoc,Nat.add_assoc]

theorem revHead (a : Env) (x : Wire) (xs : Bus) :
    unsigned a (x :: xs).reverse = unsigned a xs.reverse + 2^xs.length * bit (readW a x) := by
  have h := revPush a xs [x]
  rw [unsigned,unsigned,Nat.mul_zero,Nat.add_zero] at h
  exact h

theorem addAdvance (out old base left right x y s c : Nat)
    (ih : out + base*old = left+right)
    (step : s + 2*c = x+y+old) :
    out + base*s + (base*2)*c = (left + base*x) + (right + base*y) := by
  rw [Nat.add_assoc out,Rank.reassoc,← Nat.mul_add,step,Nat.add_comm (x+y) old,
      Nat.mul_add,← Nat.add_assoc out,ih,Nat.mul_add,Nat.add_assoc left,
      Nat.add_left_comm right (base*x),Nat.add_assoc left]

def ripple (p : Constants) (x y : Bus) (sub : Bool) (w : Nat) :=
  steps (adderStep p x y sub) ([],if sub then p.one else p.zero) w

theorem rippleSize (p : Constants) (x y : Bus) (sub : Bool) (w i : Nat) :
    (ripple p x y sub w i).value.fst.length = w := by
  induction w with
  | zero => rfl
  | succ w ih => exact congrArg Nat.succ ih

theorem rippleSum (p : Constants) (a : Env) (x y : Bus) (sub : Bool) (w i : Nat)
    (ok : valid a (ripple p x y sub w i).rows) :
    unsigned a (ripple p x y sub w i).value.fst.reverse +
      2^w * bit (readW a (ripple p x y sub w i).value.snd) =
    (bit (readW a (if sub then p.one else p.zero)) + prefixSum p a x false w) +
      prefixSum p a y sub w := by
  induction w with
  | zero =>
    have h (b : Nat) : 0+1*b = b := by rw [Nat.one_mul,Nat.zero_add]
    exact h _
  | succ w ih =>
    let pre := ripple p x y sub w i
    let u := x.getD w p.zero
    let v := flipIf (y.getD w p.zero) sub
    let c := pre.value.snd
    have h := (validSeq a (ripple p x y sub w) (adderStep p x y sub w) i).mp ok
    have step := (validSeq a (full u v c)
      (fun sc => done (sc.fst :: pre.value.fst,sc.snd)) pre.next).mp h.right
    have e := numericFull a pre.next u v c step.left
    have adv := addAdvance _ _ _ _ _ _ _ _ _ (ih h.left) e
    have rv := revHead a (plain (pre.next+1)) pre.value.fst
    have len : pre.value.fst.length = w := rippleSize p x y sub w i
    rw [len,readPlain] at rv
    rw [prefixSum,prefixSum,← Nat.add_assoc (bit _) (prefixSum p a x false w)]
    have finish : unsigned a (plain (pre.next+1) :: pre.value.fst).reverse +
        2^(w+1)*bit (readW a (plain (pre.next+4))) =
        (bit (readW a (if sub then p.one else p.zero)) + prefixSum p a x false w +
          2^w * bit (readW a u)) + (prefixSum p a y sub w + 2^w*bit (readW a v)) := by
      rw [rv,readPlain,Nat.pow_succ]
      exact adv
    exact finish

theorem wordSum (p : Constants) (a : Env) (x y : Bus) (sub : Bool) (w i : Nat)
    (ok : valid a (plus p w x y sub i).rows) :
    unsigned a (plus p w x y sub i).value.fst +
      2^w * bit (readW a (plus p w x y sub i).value.snd) =
    (bit (readW a (if sub then p.one else p.zero)) + prefixSum p a x false w) +
      prefixSum p a y sub w := by
  have h := (validSeq a (ripple p x y sub w) (fun sc => done (sc.fst.reverse,sc.snd)) i).mp ok
  exact rippleSum p a x y sub w i h.left

#print axioms revPush
#print axioms revHead
#print axioms addAdvance
#print axioms rippleSize
#print axioms rippleSum
#print axioms wordSum
end SatReview.Gen


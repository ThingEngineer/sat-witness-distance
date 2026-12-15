import Comparison
namespace SatReview.Gen

theorem selectRule (a : Env) (i : Nat) (c x y : Wire)
    (ok : valid a (muxBit c x y i).rows) :
    readW a (muxBit c x y i).value = if readW a c then readW a x else readW a y := by
  have h := (validSeq a (binary and2 c x)
    (fun u => seqB (binary and2 (neg c) y) (fun v => binary or2 u v)) i).mp ok
  have t := (validSeq a (binary and2 (neg c) y) (fun v => binary or2 (plain i) v) (i+1)).mp h.right
  have u := (binaryRule a and2 c x i).mp h.left
  have v := (binaryRule a and2 (neg c) y (i+1)).mp t.left
  have z := (binaryRule a or2 (plain i) (plain (i+1)) (i+2)).mp t.right
  have nc : readW a (neg c) = !(readW a c) := by
    have e := readFlip a c true
    cases e1 : readW a c <;> rw [e1] at e <;> exact e
  rw [readPlain,readPlain,u,v,nc] at z
  have r : (muxBit c x y i).value = plain (i+2) := rfl
  rw [r,readPlain,z]
  exact selectBit _ _ _

def muxStep (p : Constants) (c : Wire) (x y : Bus) (j : Nat) (acc : Bus) : Build Bus 84 :=
  seqB (muxBit c (x.getD j p.zero) (y.getD j p.zero)) fun z => done (z :: acc)

def muxes (p : Constants) (c : Wire) (x y : Bus) (w : Nat) :=
  steps (muxStep p c x y) [] w

theorem muxLength (p : Constants) (c : Wire) (x y : Bus) (w i : Nat) :
    (muxes p c x y w i).value.length = w := by
  induction w with
  | zero => rfl
  | succ w ih => exact congrArg Nat.succ ih

theorem selectedDigit (a : Env) (p : Constants) (x y : Bus) (j : Nat) (b : Bool) :
    readW a (flipIf ((if b then x else y).getD j p.zero) false) =
      (if b then readW a (x.getD j p.zero) else readW a (y.getD j p.zero)) := by
  cases b <;> rfl

theorem muxCorrect (a : Env) (p : Constants) (c : Wire) (x y : Bus) (w i : Nat)
    (ok : valid a (muxes p c x y w i).rows) :
    unsigned a (muxes p c x y w i).value.reverse =
      prefixSum p a (if readW a c then x else y) false w := by
  induction w with
  | zero => rfl
  | succ w ih =>
    let pre := muxes p c x y w i
    let gate := muxBit c (x.getD w p.zero) (y.getD w p.zero)
    have h := (validSeq a (muxes p c x y w) (muxStep p c x y w) i).mp ok
    have u := (validSeq a gate (fun z => done (z :: pre.value)) pre.next).mp h.right
    have e := selectRule a pre.next c (x.getD w p.zero) (y.getD w p.zero) u.left
    have b := revHead a (gate pre.next).value pre.value
    have l : pre.value.length = w := muxLength p c x y w i
    have v : unsigned a pre.value.reverse = _ := ih h.left
    have s : readW a (gate pre.next).value = _ := e
    rw [l,v,s] at b
    rw [prefixSum,selectedDigit]
    exact b

theorem chooseValue (a : Env) (p : Constants) (c : Wire) (x y : Bus) (w i : Nat)
    (ok : valid a (choose p w c x y i).rows) :
    unsigned a (choose p w c x y i).value =
      prefixSum p a (if readW a c then x else y) false w := by
  have h := (validSeq a (muxes p c x y w) (fun xs => done xs.reverse) i).mp ok
  exact muxCorrect a p c x y w i h.left

theorem revLength (xs ys : Bus) : (List.reverseAux xs ys).length = xs.length + ys.length := by
  induction xs generalizing ys with
  | nil => exact (Nat.zero_add _).symm
  | cons x xs ih =>
    have h : (List.reverseAux (x :: xs) ys).length = xs.length + (x :: ys).length :=
      ih (x :: ys)
    rw [h,List.length_cons,List.length_cons,Nat.succ_add,Nat.add_succ]

theorem plusLength (p : Constants) (x y : Bus) (s : Bool) (w i : Nat) :
    (plus p w x y s i).value.fst.length = w :=
  (revLength (ripple p x y s w i).value.fst []).trans (rippleSize p x y s w i)

theorem chooseLength (p : Constants) (c : Wire) (x y : Bus) (w i : Nat) :
    (choose p w c x y i).value.length = w :=
  (revLength (muxes p c x y w i).value []).trans (muxLength p c x y w i)

#print axioms selectRule
#print axioms muxLength
#print axioms selectedDigit
#print axioms muxCorrect
#print axioms chooseValue
#print axioms revLength
#print axioms plusLength
#print axioms chooseLength
end SatReview.Gen


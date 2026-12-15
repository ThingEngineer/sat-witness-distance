import Survivors
namespace SatReview.Gen.Hist
open Names
variable {r w i n j : Nat} {a : Env} {p : Constants} {x y : Bus}

def Pins (p : Constants) (a : Env) := readW a p.zero = false ∧ readW a p.one = true

theorem powJoin (r k : Nat) : 2^(r+k) = 2^r*2^k := by
  induction k with
  | zero => exact (Nat.mul_one _).symm
  | succ k ih => rw [Nat.add_succ,Nat.pow_succ,ih,Rank.reassoc,Nat.pow_succ]

theorem widthSplit (h : r ≤ w) : r+(w-r) = w := by
  cases Nat.le.dest h with
  | intro k e => rw [← e,Rank.subtractPrefix]

theorem powMono (h : r ≤ w) : 2^r ≤ 2^w := by
  have t := Nat.mul_le_mul_left (2^r) (show 1 ≤ 2^(w-r) from powPos _)
  rw [Nat.mul_one,← powJoin,widthSplit h] at t
  exact t

theorem fitDivisor {b : Nat} (h : r < w) (e : b ≤ 2^r) : 2*b ≤ 2^w := by
  have a := powMono (r:=r+1) h
  rw [Nat.pow_succ,Nat.mul_comm] at a
  exact Nat.le_trans (Nat.mul_le_mul_left _ e) a

theorem appendSize (x y : Bus) : (x ++ y).length = x.length + y.length := by
  induction x with
  | nil => exact (Nat.zero_add _).symm
  | cons _ _ ih => rw [List.cons_append,List.length_cons,List.length_cons,ih,Nat.succ_add]

theorem appendWord (a : Env) (x y : Bus) :
    unsigned a (x ++ y) = unsigned a x + 2^x.length * unsigned a y := by
  induction x with
  | nil => exact ((Nat.zero_add _).trans (Nat.one_mul _)).symm
  | cons x xs ih =>
    rw [List.cons_append,unsigned,ih,unsigned,Nat.mul_add,Nat.add_assoc,
        List.length_cons,Nat.pow_succ,Nat.mul_comm _ 2,Rank.reassoc]

theorem quotientSize (p : Constants) (w b i : Nat) (x : Bus) :
    (divide p w b x i).value.fst.length = w := by
  have go (k : Nat) :
      (steps (divStep p w b (x.reverse.take w)) ([],number p w 0) k i).value.fst.length = k := by
    induction k with
    | zero => rfl
    | succ k ih => exact congrArg Nat.succ ih
  exact go w

theorem unsignedSmall (a : Env) (p : Constants) (x : Bus) : unsigned a x < 2^x.length := by
  have e := (addrEncoding a p x.length x).left
  rw [addrUnsigned] at e
  exact e

theorem digitsAt (a : Env) (p : Constants) (x : Bus) (n : Nat) (h : n < x.length) :
    readW a (x.getD n p.zero) = digit (unsigned a x) n := by
  have t := (addrEncoding a p x.length x).right n h
  rw [addrUnsigned] at t
  exact t

theorem lookupExact {d : List Nat} (pos : 0 < i) (len : r ≤ x.length)
    (small : unsigned a x < 2^r) (fit : d.getD (unsigned a x) 0 < 2^r)
    (ok : valid a (lookup p r x d i).rows) :
    (lookup p r x d i).value.length = r ∧
    unsigned a (lookup p r x d i).value = d.getD (unsigned a x) 0 := by
  have e := lookupResult p x r i _ d pos a small
    (fun k hk => digitsAt a p x k (Nat.lt_of_lt_of_le hk len)) ok
  let z := (lookup p r x d i).value
  have u := addrEncoding a p r z
  have f := addressUnique p z r _ _ a u.left fit u.right e.right
  have l : z.length = r := e.left
  have q := addrUnsigned a p z
  rw [l] at q
  exact ⟨e.left,q.symm.trans f⟩

theorem compareNumber (pins : Pins p a) (len : x.length = w) (fit : n < 2^w)
    (h : valid a (plus p w x (number p w n) true i).rows) :
    let c := plus p w x (number p w n) true i
    (readW a c.value.snd = true ↔ n ≤ unsigned a x) ∧
    (readW a c.value.snd = true → n + unsigned a c.value.fst = unsigned a x) := by
  have e := compareCorrect p a x (number p w n) w i pins.right h
  rw [sameWidth _ _ _ _ (numberSize p w n),sameWidth _ _ _ _ len,
      numberValue _ _ _ _ pins.left pins.right fit] at e
  exact e

theorem noOverflow (z b x c : Nat) (h : z + b*c = x) (sm : x < b) : z = x := by
  cases c with
  | zero => exact h
  | succ c =>
    rw [Nat.mul_succ,← Nat.add_assoc] at h
    exact False.elim (Nat.not_le_of_gt sm (by rw [← h]; exact Nat.le_add_left _ _))

theorem addNumber (pins : Pins p a) (len : x.length = w) (fit : n < 2^w)
    (h : valid a (plus p w x (number p w n) false i).rows)
    (small : unsigned a x + n < 2^w) :
    unsigned a (plus p w x (number p w n) false i).value.fst = unsigned a x + n := by
  have e := wordSum p a x (number p w n) false w i h
  have z : bit (readW a (if false then p.one else p.zero)) = 0 := by
    rw [if_neg (by decide),pins.left]; rfl
  rw [z,Nat.zero_add,sameWidth _ _ _ _ len,sameWidth _ _ _ _ (numberSize p w n),
      numberValue _ _ _ _ pins.left pins.right fit] at e
  exact noOverflow _ _ _ _ e small
#print axioms powJoin
#print axioms widthSplit
#print axioms powMono
#print axioms fitDivisor
#print axioms appendSize
#print axioms appendWord
#print axioms quotientSize
#print axioms unsignedSmall
#print axioms digitsAt
#print axioms lookupExact
#print axioms compareNumber
#print axioms noOverflow
#print axioms addNumber
end SatReview.Gen.Hist

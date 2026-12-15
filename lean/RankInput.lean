import CheckSource
namespace SatReview.Gen.Hist
open Names
def allocBits (e : Nat) :=
  steps (fun _ (acc : Bus) => seqB label fun x => done (x :: acc)) [] e 1
def rankBus (e : Nat) := (allocate e 1).value.snd
def constants (e : Nat) := (allocate e 1).value.fst
def readRank (a : Env) (e : Nat) := unsigned a (rankBus e)
def extended (e : Nat) := rankBus e ++ [(constants e).zero,(constants e).zero]

theorem bitsInfo (e : Nat) (a : Env) : (allocBits e).next = e+1 ∧
    (allocBits e).value.length = e ∧ valid a (allocBits e).rows := by
  induction e with
  | zero => exact ⟨rfl,rfl,True.intro⟩
  | succ e ih =>
    let u := allocBits e
    have tail : valid a ((label u.next).rows ++ []) :=
      (joinValid _ _ _).mpr ⟨labelRule _ _,True.intro⟩
    exact ⟨congrArg Nat.succ ih.left,congrArg Nat.succ ih.right.left,
      (joinValid _ u.rows _).mpr ⟨ih.right.right,tail⟩⟩

theorem bitsAt (e : Nat) (tail : Bus) (k : Nat) (lt : k < e) :
    (List.reverseAux (allocBits e).value tail).getD k R = plain (k+1) := by
  induction e generalizing tail with
  | zero => exact False.elim (Nat.not_lt_zero _ lt)
  | succ e ih =>
    let u := allocBits e
    have t : (allocBits (e+1)).value = plain u.next :: u.value := rfl
    rw [t,List.reverseAux]
    cases Nat.lt_or_ge k e with
    | inl h => exact ih _ h
    | inr h =>
      have eq := Nat.le_antisymm (Nat.le_of_lt_succ lt) h
      have g := getHigh ⟨R,R⟩ u.value (plain u.next :: tail) 0
      have l : u.value.length = e := (bitsInfo e (fun _ => false)).right.left
      have n : u.next = e+1 := (bitsInfo e (fun _ => false)).left
      have e0 : u.value.length+0 = k := l.trans eq.symm
      rw [e0] at g
      exact g.trans (congrArg plain (n.trans (congrArg Nat.succ eq.symm)))

theorem allocationValid (e : Nat) (a : Env) : valid a (allocate e 1).rows := by
  let u := allocBits e
  exact (joinValid a u.rows _).mpr ⟨(bitsInfo e a).right.right,
    (joinValid a (label u.next).rows _).mpr ⟨labelRule _ _,
      (joinValid a (label (u.next+1)).rows []).mpr ⟨labelRule _ _,True.intro⟩⟩⟩

theorem constantsAt (e : Nat) : constants e = ⟨plain (e+1),plain (e+2)⟩ :=
  congrArg (fun i => Constants.mk (plain i) (plain (i+1))) (bitsInfo e (fun _ => false)).left

theorem allocated (e : Nat) : (allocate e 1).next = e+3 :=
  congrArg (fun i : Nat => i+1+1) (bitsInfo e (fun _ => false)).left

theorem rankLength (e : Nat) : (rankBus e).length = e+1 :=
  congrArg Nat.succ ((revLength (allocBits e).value []).trans (bitsInfo e (fun _ => false)).right.left)

theorem rankRead (a : Env) (e k : Nat) (lt : k < e+1) :
    readW a ((rankBus e).getD k R) = a k := by
  cases k with
  | zero => exact readPlain a 0
  | succ k =>
    have g : (rankBus e).getD (k+1) R = plain (k+1) :=
      bitsAt e [] k (Nat.lt_of_succ_lt_succ lt)
    rw [g,readPlain]

theorem rankDigits (a : Env) (e k : Nat) (lt : k < e+1) :
    a k = digit (readRank a e) k := by
  have h : k < (rankBus e).length := by rw [rankLength];exact lt
  exact (rankRead a e k lt).symm.trans (digitsAt a ⟨R,R⟩ _ _ h)

theorem rankBound (a : Env) (e : Nat) : readRank a e < 2^(e+1) := by
  have h := unsignedSmall a ⟨R,R⟩ (rankBus e)
  rw [rankLength] at h
  exact h

theorem extendedSize (e : Nat) : (extended e).length = e+1+2 := by
  unfold extended
  rw [appendSize,rankLength]
  rfl

theorem extendedValue (e : Nat) (a : Env) (pins : Pins (constants e) a) :
    unsigned a (extended e) = readRank a e := by
  unfold extended
  rw [appendWord,unsigned,unsigned,unsigned,pins.left]
  rfl

def seed (e j : Nat) : Env := fun k =>
  if k < e+1 then digit j k else decide (k = e+2)

theorem seedPins (e j : Nat) : Pins (constants e) (seed e j) := by
  rw [constantsAt]
  have p (k : Nat) : readW (seed e j) (plain k) = seed e j k := readPlain _ _
  have z : seed e j (e+1) = false := by
    unfold seed
    rw [if_neg (Nat.lt_irrefl _),decide_eq_false (fun h => Nat.not_succ_le_self (e+1) (Nat.le_of_eq h.symm))]
  have o : seed e j (e+2) = true := by
    unfold seed
    rw [if_neg (fun h => Nat.not_le_of_gt h (Nat.le_succ _)),decide_eq_true rfl]
  exact ⟨(p _).trans z,(p _).trans o⟩

theorem seedRank (e j : Nat) (lt : j < 2^(e+1)) : readRank (seed e j) e = j := by
  apply digitsInject _ _ (e+1)
  · intro k hk
    rw [← rankDigits _ _ _ hk]
    exact if_pos hk
  · rw [shiftSmall _ _ (rankBound _ _),shiftSmall _ _ lt]

theorem prefixRank {e : Nat} {a b : Env} (x : Pins (constants e) a)
    (y : Pins (constants e) b) (eq : readRank a e = readRank b e) :
    preserve a b (allocate e 1).next := by
  rw [allocated]
  rw [constantsAt] at x y
  have u : b (e+1) = a (e+1) := (readPlain b _).symm.trans
    ((y.left.trans x.left.symm).trans (readPlain a _))
  have v : b (e+2) = a (e+2) := (readPlain b _).symm.trans
    ((y.right.trans x.right.symm).trans (readPlain a _))
  apply keepNext _ v
  apply keepNext _ u
  intro k hk
  rw [rankDigits b e k hk,rankDigits a e k hk,eq]
#print axioms bitsInfo
#print axioms bitsAt
#print axioms allocationValid
#print axioms constantsAt
#print axioms allocated
#print axioms rankLength
#print axioms rankRead
#print axioms rankDigits
#print axioms rankBound
#print axioms extendedSize
#print axioms extendedValue
#print axioms seedPins
#print axioms seedRank
#print axioms prefixRank
end SatReview.Gen.Hist

import Words
namespace SatReview.Gen

abbrev Env := Nat → Bool
def readW (a : Env) (w : Wire) := a w.id == w.pos
def value (a : Env) (c : Row) := readW a c.x || readW a c.y || readW a c.z
def valid (a : Env) : Rows → Prop
  | [] => True
  | c :: cs => value a c = true ∧ valid a cs

theorem readPlain (a : Env) (i : Nat) : readW a (plain i) = a i := by
  unfold readW plain
  cases a i <;> rfl

theorem readFlip (a : Env) (x : Wire) (b : Bool) :
    readW a (flipIf x b) = xor2 (readW a x) b := by
  cases x with
  | mk i o p =>
    cases b <;> cases p <;> unfold readW flipIf <;> cases a i <;> rfl

theorem joinValid (a : Env) (p q : Rows) :
    valid a (p ++ q) ↔ valid a p ∧ valid a q := by
  induction p with
  | nil => exact ⟨fun h => ⟨True.intro,h⟩, fun h => h.right⟩
  | cons c cs ih =>
    rw [List.cons_append, valid, valid]
    exact ⟨fun h => ⟨⟨h.left,(ih.mp h.right).left⟩,(ih.mp h.right).right⟩,
      fun h => ⟨h.left.left,ih.mpr ⟨h.left.right,h.right⟩⟩⟩

theorem validSeq {α β : Type} {k l : Nat} (a : Env) (p : Build α k)
    (q : α → Build β l) (i : Nat) :
    valid a (seqB p q i).rows ↔ valid a (p i).rows ∧
    valid a (q (p i).value (p i).next).rows := joinValid a _ _

theorem rowRule (a : Env) (f : Op2) (x y z : Wire) (i j : Bool) :
    value a (forbidden f x y z i j) =
      (xor2 (readW a x) i || xor2 (readW a y) j || xor2 (readW a z) (!(f i j))) := by
  unfold value forbidden
  rw [readFlip,readFlip,readFlip]

theorem tableRule (a : Env) (f : Op2) (x y z : Wire) :
    valid a (table f x y z) ↔ readW a z = f (readW a x) (readW a y) := by
  unfold table
  rw [valid,valid,valid,valid,valid,rowRule,rowRule,rowRule,rowRule]
  cases readW a x <;> cases readW a y <;> cases readW a z <;>
    cases f false false <;> cases f false true <;> cases f true false <;> cases f true true <;> decide

theorem labelRule (a : Env) (i : Nat) : valid a (label i).rows := by
  have h : value a ⟨plain i,neg (plain i),R⟩ = true := by
    unfold value readW plain neg
    cases a i <;> rfl
  exact ⟨h,True.intro⟩

theorem binaryRule (a : Env) (f : Op2) (x y : Wire) (i : Nat) :
    valid a (binary f x y i).rows ↔ a i = f (readW a x) (readW a y) := by
  have eq := tableRule a f x y (plain i)
  rw [readPlain] at eq
  have h := joinValid a (label i).rows (table f x y (plain i))
  exact ⟨fun p => eq.mp (h.mp p).right, fun p => h.mpr ⟨labelRule a i,eq.mpr p⟩⟩

structure Cell (a : Env) (i : Nat) (x y c : Bool) : Prop where
  t : a i = xor2 x y
  s : a (i+1) = sumBit x y c
  u : a (i+2) = and2 x y
  v : a (i+3) = and2 (xor2 x y) c
  k : a (i+4) = carry x y c

theorem peel {α β : Type} {k l : Nat} {P : Prop} (a : Env) (p : Build α k)
    (q : α → Build β l) (i : Nat)
    (tail : valid a (q (p i).value (p i).next).rows ↔ P) :
    valid a (seqB p q i).rows ↔ valid a (p i).rows ∧ P := by
  have h := validSeq a p q i
  exact ⟨fun e => ⟨(h.mp e).left,tail.mp (h.mp e).right⟩,
    fun e => h.mpr ⟨e.left,tail.mpr e.right⟩⟩

theorem fullRule (a : Env) (i : Nat) (x y c : Wire) :
    valid a (full x y c i).rows ↔ Cell a i (readW a x) (readW a y) (readW a c) := by
  unfold full
  have parts : valid a (full x y c i).rows ↔
      valid a (binary xor2 x y i).rows ∧ valid a (binary xor2 (plain i) c (i+1)).rows ∧
      valid a (binary and2 x y (i+2)).rows ∧ valid a (binary and2 (plain i) c (i+3)).rows ∧
      valid a (binary or2 (plain (i+2)) (plain (i+3)) (i+4)).rows ∧ True := by
    unfold full
    apply peel
    apply peel
    apply peel
    apply peel
    apply validSeq
  apply Iff.trans parts
  have t := binaryRule a xor2 x y i
  have s := binaryRule a xor2 (plain i) c (i+1)
  have u := binaryRule a and2 x y (i+2)
  have v := binaryRule a and2 (plain i) c (i+3)
  have k := binaryRule a or2 (plain (i+2)) (plain (i+3)) (i+4)
  rw [readPlain] at s v
  rw [readPlain, readPlain] at k
  constructor
  · intro h
    have et := t.mp h.left
    have es := s.mp h.right.left
    have eu := u.mp h.right.right.left
    have ev := v.mp h.right.right.right.left
    have ek := k.mp h.right.right.right.right.left
    rw [et] at es ev
    rw [eu,ev] at ek
    exact ⟨et,es,eu,ev,ek⟩
  · intro h
    exact ⟨t.mpr h.t,s.mpr (by rw [h.t]; exact h.s),u.mpr h.u,
      v.mpr (by rw [h.t]; exact h.v),k.mpr (by rw [h.u,h.v]; exact h.k),True.intro⟩

theorem numericFull (a : Env) (i : Nat) (x y c : Wire)
    (h : valid a (full x y c i).rows) :
    bit (a (i+1)) + 2*bit (a (i+4)) = bit (readW a x)+bit (readW a y)+bit (readW a c) := by
  have p := (fullRule a i x y c).mp h
  rw [p.s,p.k]
  exact fullAdder _ _ _

#print axioms readPlain
#print axioms readFlip
#print axioms joinValid
#print axioms validSeq
#print axioms rowRule
#print axioms tableRule
#print axioms labelRule
#print axioms binaryRule
#print axioms peel
#print axioms fullRule
#print axioms numericFull
end SatReview.Gen


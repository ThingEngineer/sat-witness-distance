import Builder
namespace SatReview.Gen

abbrev Bus := List Wire
structure Constants where
  zero : Wire
  one : Wire

def digit (v j : Nat) : Bool := (v >>> j) % 2 == 1
def number (p : Constants) (w v : Nat) : Bus :=
  (List.range w).map (fun j => if digit v j then p.one else p.zero)

def or2 (x y : Bool) := x || y
def and2 (x y : Bool) := x && y

def full (x y c : Wire) : Build (Wire × Wire) 140 :=
  seqB (binary xor2 x y) fun t =>
  seqB (binary xor2 t c) fun s =>
  seqB (binary and2 x y) fun u =>
  seqB (binary and2 t c) fun v =>
  seqB (binary or2 u v) fun k => done (s,k)

def muxBit (c x y : Wire) : Build Wire 84 :=
  seqB (binary and2 c x) fun a =>
  seqB (binary and2 (neg c) y) fun b =>
  binary or2 a b

def adderStep (p : Constants) (x y : Bus) (sub : Bool) (j : Nat)
    (acc : Bus × Wire) : Build (Bus × Wire) 140 :=
  seqB (full (x.getD j p.zero) (flipIf (y.getD j p.zero) sub) acc.snd)
    fun sc => done (sc.fst :: acc.fst, sc.snd)

def plus (p : Constants) (w : Nat) (x y : Bus) (sub : Bool) :
    Build (Bus × Wire) (140*w) :=
  seqB (steps (adderStep p x y sub) ([],if sub then p.one else p.zero) w)
    fun sc => done (sc.fst.reverse,sc.snd)

def choose (p : Constants) (w : Nat) (c : Wire) (x y : Bus) : Build Bus (84*w) :=
  seqB (steps (fun j (a : Bus) =>
    seqB (muxBit c (x.getD j p.zero) (y.getD j p.zero)) fun z => done (z :: a)) [] w)
    fun bits => done bits.reverse

def divStep (p : Constants) (w b : Nat) (rev : Bus) (j : Nat)
    (qr : Bus × Bus) : Build (Bus × Bus) (224*w) :=
  let shifted := rev.getD j p.zero :: qr.snd.take (w-1)
  resetCost (
    seqB (plus p w shifted (number p w b) true) fun trial =>
    seqB (choose p w trial.snd trial.fst shifted) fun rem =>
    done (trial.snd :: qr.fst,rem)) (Rank.addProduct 140 84 w).symm

def divide (p : Constants) (w b : Nat) (x : Bus) :
    Build (Bus × Bus) (224*w*w) :=
  steps (divStep p w b (x.reverse.take w)) ([],number p w 0) w

def tailSelect (p : Constants) (w qb qt : Nat) (x body : Bus) :
    Build Bus (364*w) :=
  resetCost (
    seqB (plus p w x (number p w qb) true) fun diff =>
    seqB (plus p w diff.fst (number p w qt) false) fun tail =>
    choose p w diff.snd tail.fst body)
    (by rw [← Rank.addProduct,← Rank.addProduct])

-- Input literal ID is zero-based. Short nonempty clauses are padded by repetition.
-- An empty clause becomes three copies of the false constant.
abbrev Source := List (List (Nat × Bool))
def clauseStep (p : Constants) (word : Bus) (cl : List (Nat × Bool))
    (acc : Wire) : Build Wire 84 :=
  let xs := cl.map (fun l => flipIf (word.getD l.fst p.zero) (!l.snd))
  let x := xs.getD 0 p.zero
  let y := xs.getD 1 x
  let z := xs.getD 2 y
  seqB (binary or2 x y) fun a =>
  seqB (binary or2 a z) fun b =>
  binary and2 acc b

def checkSource (p : Constants) (word : Bus) (f : Source) : Build Wire (84*f.length) :=
  steps (fun j => clauseStep p word (f.getD j [])) p.one f.length

theorem fullFresh (x y c : Wire) (i : Nat) :
    (full x y c i).next = i+5 ∧ (full x y c i).value = (plain (i+1),plain (i+4)) ∧
    (full x y c i).rows.length = 25 := ⟨rfl,rfl,rfl⟩

theorem binaryNext (f : Op2) (x y : Wire) (i : Nat) :
    (binary f x y i).next = i+1 ∧ (binary f x y i).value = plain i := ⟨rfl,rfl⟩

theorem plusNext (p : Constants) (w : Nat) (x y : Bus) (s : Bool) (i : Nat) :
    (plus p w x y s i).next = i+5*w := by
  have h : (steps (adderStep p x y s) ([],if s then p.one else p.zero) w i).next = i+5*w := by
    induction w with
    | zero => rfl
    | succ w ih =>
      rw [Nat.mul_succ 5, ← Nat.add_assoc, ← ih]
      rfl
  exact h

theorem chooseNext (p : Constants) (w : Nat) (c : Wire) (x y : Bus) (i : Nat) :
    (choose p w c x y i).next = i+3*w := by
  induction w with
  | zero => rfl
  | succ w ih =>
    rw [Nat.mul_succ 3, ← Nat.add_assoc, ← ih]
    rfl

#print axioms fullFresh
#print axioms binaryNext
#print axioms plusNext
#print axioms chooseNext
end SatReview.Gen


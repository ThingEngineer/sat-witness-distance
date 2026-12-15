import GeneratedRecovery
namespace SatReview.Gen.Hist.Walsh
open Names
-- Normalize two unsigned counts by removing matched pairs.
structure Z where
  pos : Nat
  neg : Nat
  reduced : pos = 0 ∨ neg = 0

def diff : Nat → Nat → Z
  | a,0 => ⟨a,0,Or.inr rfl⟩
  | 0,b+1 => ⟨0,b+1,Or.inl rfl⟩
  | a+1,b+1 => diff a b

def num (n : Nat) : Z := ⟨n,0,Or.inr rfl⟩
def mag (x : Z) := x.pos+x.neg
instance : Add Z := ⟨fun x y => diff (x.pos+y.pos) (x.neg+y.neg)⟩
instance : Neg Z := ⟨fun x => diff x.neg x.pos⟩
instance : Mul Z := ⟨fun x y => diff (x.pos*y.pos+x.neg*y.neg) (x.pos*y.neg+x.neg*y.pos)⟩

theorem diagDiff (a b c : Nat) : diff (a+c) (b+c) = diff a b := by
  induction c with
  | zero => rfl
  | succ _ ih => exact ih

theorem diffZero (a : Nat) : diff 0 a = ⟨0,a,Or.inl rfl⟩ := by cases a <;> rfl

theorem diffNum (a : Nat) : diff a 0 = num a := by cases a <;> rfl

theorem canon (x : Z) : diff x.pos x.neg = x := by
  cases x with
  | mk a b h =>
    cases h with
    | inl e => cases e; exact diffZero _
    | inr e => cases e; exact diffNum _

theorem sameDiff {a b c d : Nat} (h : a+d = c+b) : diff a b = diff c d := by
  rw [← diagDiff a b d,h,Nat.add_comm b d,diagDiff]

theorem magDiff (a b : Nat) : mag (diff a b) = delta a b := by
  induction a generalizing b with
  | zero =>
    rw [diffZero]
    exact (Nat.zero_add _).trans (gapEq (Nat.zero_add _)).left.symm
  | succ a ih =>
    cases b with
    | zero => exact (gapEq (Nat.zero_add _)).right.symm
    | succ b => exact (ih b).trans (deltaShift a b 1).symm

theorem numInj {a b : Nat} (h : num a = num b) : a = b :=
  congrArg Z.pos h

theorem diffNeg (a b : Nat) : -(diff a b) = diff b a := by
  induction a generalizing b with
  | zero => rw [diffZero]; rfl
  | succ a ih =>
    cases b with
    | zero => rfl
    | succ b => exact ih b
#print axioms diagDiff
#print axioms diffZero
#print axioms diffNum
#print axioms canon
#print axioms sameDiff
#print axioms magDiff
#print axioms numInj
#print axioms diffNeg
end SatReview.Gen.Hist.Walsh

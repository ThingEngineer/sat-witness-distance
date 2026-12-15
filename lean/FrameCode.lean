import MachinePath
namespace SatReview.Gen.Hist.VM
open Names
abbrev Bank := List Bits

-- Each frame consists of tagged payload bits and one false end marker.
def frame : Bits → Bits → Bits
  | [],t => false::t
  | b::bs,t => true::b::frame bs t

def pack : Bank → Bits
  | [] => []
  | x::xs => frame x (pack xs)

def mass : Bank → Nat
  | [] => 0
  | x::xs => x.length + mass xs

def Loaded (c : Code) (p : Nat) (chunk : Code) :=
  ∀ i op, chunk.get? i = some op → Fetch c (p+i) op

variable {c a b : Code} {p : Nat}

theorem getLeft (a b : Code) (i : Nat) (op : Op) (h : a.get? i = some op) :
    (a ++ b).get? i = some op := by
  induction a generalizing i with
  | nil => cases i <;> cases h
  | cons v vs ih =>
    cases i with
    | zero => exact h
    | succ i => exact ih i h

theorem getRight (a b : Code) (i : Nat) :
    (a ++ b).get? (a.length+i) = b.get? i := by
  induction a with
  | nil => rw [List.length_nil,Nat.zero_add]; rfl
  | cons v vs ih =>
    rw [List.length_cons,Nat.succ_add]
    exact ih

theorem loaded (c : Code) : Loaded c 0 c := by
  intro i op h
  rw [Nat.zero_add]
  exact h

theorem firstPart (h : Loaded c p (a ++ b)) : Loaded c p a :=
  fun i op e => h i op (getLeft a b i op e)

theorem lastPart (h : Loaded c p (a ++ b)) : Loaded c (p+a.length) b := by
  intro i op e
  rw [Nat.add_assoc]
  exact h _ op ((getRight a b i).trans e)

theorem pushOther {j : Nat} {d v : Bool} (e : Fetch c p (.push (!d) v j)) (x y : Bits) :
    Path c (site p d x y) 1 (site j d x (v::y)) := by
  have a := pushHere e y x
  rw [siteSwap,siteSwap] at a
  exact a

def rev : Bits → Bits → Bits
  | [],y => y
  | v::x,y => rev x (v::y)

theorem revLen (x y : Bits) : (rev x y).length = x.length + y.length := by
  induction x generalizing y with
  | nil => rw [List.length_nil,Nat.zero_add]; rfl
  | cons v x ih => rw [rev,ih,List.length_cons,List.length_cons,Nat.succ_add,Nat.add_succ]

theorem revTwice (x y z : Bits) : rev (rev x y) z = rev y (x ++ z) := by
  induction x generalizing y with
  | nil => rfl
  | cons v _ ih => exact ih (v::y)

theorem undo (x : Bits) : rev (rev x []) [] = x := by
  have h : x ++ [] = x := by
    induction x with
    | nil => rfl
    | cons v x ih => exact congrArg (List.cons v) ih
  rw [revTwice,h]; rfl
#print axioms getLeft
#print axioms getRight
#print axioms loaded
#print axioms firstPart
#print axioms lastPart
#print axioms pushOther
#print axioms revLen
#print axioms revTwice
#print axioms undo
end SatReview.Gen.Hist.VM

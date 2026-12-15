import ExactIsolation
namespace SatReview.Gen.Hist.VM
open Names
abbrev Code := List Op
def Fetch (c : Code) (p : Nat) (op : Op) := c.get? p = some op

-- A deterministic segment made entirely of genuine stack-machine steps.
inductive Path (c : Code) : State → Nat → State → Prop where
  | stay (s : State) : Path c s 0 s
  | push {s : State} {d b : Bool} {j : Nat} (e : Fetch c s.pc (.push d b j)) :
      Path c s 1 (nextState s false (.push d b j))
  | pop {s : State} {d : Bool} {i j k : Nat} (e : Fetch c s.pc (.pop d i j k)) :
      Path c s 1 (nextState s false (.pop d i j k))
  | join {s u v : State} {a b : Nat} : Path c s a u → Path c u b v → Path c s (a+b) v

variable {c : Code} {s u : State} {k : Nat}

theorem dropAfter (a b : Nat) (l : Bits) : (l.drop a).drop b = l.drop (a+b) := by
  induction a generalizing l with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih =>
    rw [Nat.succ_add]
    cases l with
    | nil => cases b <;> rfl
    | cons _ xs => exact ih xs

theorem runPath (h : Path c s k u) (t : Nat) (b : Bits) :
    execute c (k+t) s b = execute c t u (b.drop k) := by
  induction h generalizing b t with
  | stay => rw [Nat.zero_add]; rfl
  | @push st d v j e =>
    unfold Fetch at e
    rw [Nat.succ_add,Nat.zero_add,execute,e]
    cases d <;> rfl
  | @pop st d i j k e =>
    unfold Fetch at e
    rw [Nat.succ_add,Nat.zero_add,execute,e]
    cases d <;> rfl
  | join _ _ l r =>
    rw [Nat.add_assoc,l,r,dropAfter]

def site (p : Nat) (d : Bool) (x y : Bits) : State :=
  if d then ⟨p,y,x⟩ else ⟨p,x,y⟩

theorem siteSwap (p : Nat) (d : Bool) (x y : Bits) :
    site p (!d) y x = site p d x y := by cases d <;> rfl

theorem pushHere {p j : Nat} {d b : Bool} (e : Fetch c p (.push d b j)) (x y : Bits) :
    Path c (site p d x y) 1 (site j d (b::x) y) := by
  cases d <;> exact Path.push (s:=⟨p,_,_⟩) e

theorem popHere {p i j k : Nat} {d : Bool} (e : Fetch c p (.pop d i j k)) (x y : Bits) :
    Path c (site p d x y) 1 (site (popNext x i j k) d (x.drop 1) y) := by
  cases d <;> exact Path.pop (s:=⟨p,_,_⟩) e
#print axioms dropAfter
#print axioms runPath
#print axioms siteSwap
#print axioms pushHere
#print axioms popHere
end SatReview.Gen.Hist.VM

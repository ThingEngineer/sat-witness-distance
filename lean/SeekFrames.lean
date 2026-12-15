import FrameMove
namespace SatReview.Gen.Hist.VM
open Names
def walk (d : Bool) : Nat → Nat → Nat → Code
  | 0,p,j => [.push false false (p+1),.pop false j j j]
  | i+1,p,j => moveCode p d (p+6) ++ walk d i (p+6) j

def width (i : Nat) := 6*i+2

theorem lenCat {α : Type} (a b : List α) : (a++b).length = a.length+b.length := by
  induction a with
  | nil => rw [List.length_nil,Nat.zero_add]; rfl
  | cons v a ih => rw [List.length_cons,Nat.succ_add]; exact congrArg Nat.succ ih

theorem walkSize (d : Bool) (i p j : Nat) : (walk d i p j).length = width i := by
  induction i generalizing p with
  | zero => rfl
  | succ i ih =>
    rw [walk,lenCat,ih,width,width,Nat.mul_succ,Nat.add_comm (6*i) 6,Nat.add_assoc 6]
    rfl

def save : Bank → Bank → Bank
  | [],v => v
  | x::xs,v => save xs (rev x []::v)

def distance : Bank → Nat
  | [] => 2
  | x::xs => (1+(4*x.length+1)) + distance xs

variable {c : Code} {p j : Nat} {d : Bool}
theorem jump (l : Loaded c p (walk d 0 p j)) (x y : Bits) :
    Path c (site p d x y) 2 (site j d x y) := by
  have r (a b : Bits) : Path c ⟨p,a,b⟩ 2 ⟨j,a,b⟩ :=
    (pushHere (l 0 (.push false false (p+1)) rfl) a b).join
      (popHere (l 1 (.pop false j j j) rfl) (false::a) b)
  cases d <;> exact r _ _

theorem traverse (xs ys zs : Bank) (l : Loaded c p (walk d xs.length p j)) :
    Path c (site p d (pack (xs++ys)) (pack zs)) (distance xs)
      (site j d (pack ys) (pack (save xs zs))) := by
  induction xs generalizing p zs with
  | nil => exact jump l _ _
  | cons x xs ih =>
    rw [List.length_cons,walk] at l
    exact (moveFrame (firstPart l) x (pack (xs++ys)) (pack zs)).join
      (ih (p:=p+6) (rev x []::zs) (lastPart l))

theorem saveTwice (xs ys zs : Bank) : save (save xs ys) zs = save ys (xs++zs) := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih =>
    rw [save,ih,save,undo]; rfl

theorem saveInfo (xs ys : Bank) :
    (save xs ys).length = xs.length+ys.length ∧
    distance (save xs ys)+2 = distance xs + distance ys := by
  induction xs generalizing ys with
  | nil => rw [save,List.length_nil,Nat.zero_add,distance,Nat.add_comm 2]; exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    rw [save,List.length_cons,distance]
    have u := ih (rev x []::ys)
    rw [List.length_cons,distance,revLen,List.length_nil,Nat.add_zero] at u
    rw [Nat.succ_add, Nat.add_comm (1+(4*x.length+1)) (distance xs),Nat.add_assoc (distance xs)]
    exact u
#print axioms lenCat
#print axioms walkSize
#print axioms jump
#print axioms traverse
#print axioms saveTwice
#print axioms saveInfo
end SatReview.Gen.Hist.VM

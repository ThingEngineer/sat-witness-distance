import SeekFrames
namespace SatReview.Gen.Hist.VM
open Names
def base (p : Nat) (xs : Bank) : State := ⟨p,pack xs,[]⟩
def focus (p : Nat) (xs ys : Bank) : State := ⟨p,pack ys,pack (save xs [])⟩

variable {c : Code} {p j i : Nat} {xs : Bank}

theorem seek (l : Loaded c p (walk false i p j)) (e : xs.length = i) (ys : Bank) :
    Path c (base p (xs++ys)) (distance xs) (focus j xs ys) := by
  cases e
  exact traverse xs ys [] l

theorem restore (l : Loaded c p (walk true i p j)) (e : xs.length = i) (ys : Bank) :
    Path c (focus p xs ys) (distance xs) (base j (xs++ys)) := by
  have v := saveInfo xs []
  have z : (save xs []).length = i := v.left.trans e
  have r : distance (save xs []) = distance xs := by
    have u : distance (save xs []) + 2 = distance xs + 2 := v.right
    rw [Nat.add_comm _ 2,Nat.add_comm (distance xs) 2] at u
    exact Rank.cancelEq u
  have h : save (save xs []) ys = xs++ys := saveTwice xs [] ys
  rw [← z] at l
  have t := traverse (save xs []) [] ys l
  have a : save xs [] ++ [] = save xs [] := by
    generalize save xs [] = r
    induction r with
    | nil => rfl
    | cons x _ ih => exact congrArg (List.cons x) ih
  rw [a,h,r] at t
  exact t

def writeCode (i : Nat) (v : Bool) (p j : Nat) : Code :=
  let q := p+width i
  walk false i p q ++ ([.push false v (q+1),.push false true (q+2)] ++
    walk true i (q+2) j)

theorem parts {a b : Code} {q : Nat} (l : Loaded c p (a++b)) (e : a.length = q) :
    Loaded c p a ∧ Loaded c (p+q) b := by
  cases e
  exact ⟨firstPart l,lastPart l⟩

theorem writePath {v : Bool} (l : Loaded c p (writeCode i v p j)) (e : xs.length = i)
    (x : Bits) (ys : Bank) :
    Path c (base p (xs++(x::ys))) (distance xs + 2 + distance xs)
      (base j (xs++((v::x)::ys))) := by
  let q := p+width i
  have a := parts (a:=walk false i p q) l (walkSize _ _ _ _)
  have r := firstPart a.right
  have u := pushHere (r 0 (.push false v (q+1)) rfl) (frame x (pack ys)) (pack (save xs []))
  have w := pushHere (r 1 (.push false true (q+2)) rfl) (v::frame x (pack ys)) (pack (save xs []))
  exact ((seek a.left e (x::ys)).join (u.join w)).join (restore (p:=q+2) (lastPart a.right) e ((v::x)::ys))
#print axioms seek
#print axioms restore
#print axioms parts
#print axioms writePath
end SatReview.Gen.Hist.VM

import FrameCode
namespace SatReview.Gen.Hist.VM
open Names
def moveCode (p : Nat) (d : Bool) (j : Nat) : Code :=
  [.push (!d) false (p+1), .pop d j j (p+2), .pop d j (p+3) (p+4),
   .push (!d) false (p+5), .push (!d) true (p+5), .push (!d) true (p+1)]

variable {c : Code} {p j : Nat} {d : Bool}
theorem moveBit (l : Loaded c p (moveCode p d j)) (v : Bool) (x y : Bits) :
    Path c (site (p+1) d (true::v::x) y) 4 (site (p+1) d x (true::v::y)) := by
  have a := popHere (l 1 (.pop d j j (p+2)) rfl) (true::v::x) y
  have b := popHere (l 2 (.pop d j (p+3) (p+4)) rfl) (v::x) y
  have e := pushOther (l 5 (.push (!d) true (p+1)) rfl) x (v::y)
  cases v with
  | false => exact ((a.join b).join (pushOther (l 3 (.push (!d) false (p+5)) rfl) x y)).join e
  | true => exact ((a.join b).join (pushOther (l 4 (.push (!d) true (p+5)) rfl) x y)).join e

theorem moveRest (l : Loaded c p (moveCode p d j)) (x y a b : Bits) :
    Path c (site (p+1) d (frame x a) (frame y b)) (4*x.length+1)
      (site j d a (frame (rev x y) b)) := by
  induction x generalizing y with
  | nil => exact popHere (l 1 (.pop d j j (p+2)) rfl) (false::a) (frame y b)
  | cons v x ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm (4*x.length),Nat.add_assoc]
    exact (moveBit l v (frame x a) (frame y b)).join (ih (v::y))

theorem moveFrame (l : Loaded c p (moveCode p d j)) (x a b : Bits) :
    Path c (site p d (frame x a) b) (1+(4*x.length+1)) (site j d a (frame (rev x []) b)) :=
  (pushOther (l 0 (.push (!d) false (p+1)) rfl) (frame x a) b).join (moveRest l x [] a b)
#print axioms moveBit
#print axioms moveRest
#print axioms moveFrame
end SatReview.Gen.Hist.VM

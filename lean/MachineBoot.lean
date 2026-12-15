import RegisterRead
namespace SatReview.Gen.Hist.VM
open Names
def reverseCode : Code :=
  [.pop false 3 1 2, .push true false 0, .push true true 0]

def zeros : Nat → Bank
  | 0 => []
  | k+1 => []::zeros k

def prepare : Nat → Nat → Code
  | 0,_ => []
  | k+1,p => .push false false (p+1) :: prepare k (p+1)

def loadCode (p : Nat) : Code :=
  [.pop true (p+4) (p+1) (p+2),.push false false (p+3),.push false true (p+3),
   .push false true p]

def boot (k : Nat) : Code := reverseCode ++ (prepare (k+1) 3 ++ loadCode (3+(k+1)))

theorem prepareSize (k p : Nat) : (prepare k p).length = k := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ (ih _)

theorem bootSize (k : Nat) : (boot k).length = 3+(k+1)+4 := by
  rw [boot,lenCat,lenCat,prepareSize,Nat.add_assoc]
  rfl

variable {c : Code}
theorem reversePath (h : Loaded c 0 reverseCode) (x y : Bits) :
    Path c ⟨0,x,y⟩ (2*x.length+1) ⟨3,[],rev x y⟩ := by
  have p := popHere (h 0 (.pop false 3 1 2) rfl)
  induction x generalizing y with
  | nil => exact p [] y
  | cons v x ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm (2*x.length) 2,Nat.add_assoc]
    cases v with
    | false =>
      exact ((p (false::x) y).join (pushHere (h 1 (.push true false 0) rfl) y x)).join (ih _)
    | true =>
      exact ((p (true::x) y).join (pushHere (h 2 (.push true true 0) rfl) y x)).join (ih _)

theorem preparePath {k p : Nat} (h : Loaded c p (prepare k p)) (a : Bank) (y : Bits) :
    Path c ⟨p,pack a,y⟩ k ⟨p+k,pack (zeros k ++ a),y⟩ := by
  induction k generalizing p a with
  | zero => exact Path.stay _
  | succ k ih =>
    have t : Loaded c p ([Op.push false false (p+1)] ++ prepare k (p+1)) := h
    have r := ih (p:=p+1) (lastPart t) ([]::a)
    have e : zeros k ++ ([]::a) = []::(zeros k ++ a) := by
      clear r t h ih
      induction k with
      | zero => rfl
      | succ k w => exact congrArg (List.cons []) w
    rw [e, Nat.add_assoc,Nat.add_comm 1 k] at r
    have u := (pushHere (t 0 (.push false false (p+1)) rfl) (pack a) y).join r
    rw [Nat.add_comm 1 k] at u
    exact u
#print axioms prepareSize
#print axioms bootSize
#print axioms reversePath
#print axioms preparePath
end SatReview.Gen.Hist.VM

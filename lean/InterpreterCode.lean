import RegisterTools
namespace SatReview.Gen.Hist.VM
open Names
-- Register 0 holds the simulated random tape and serves as the countdown.
-- Registers 1 and 2 are the simulated stacks. All deeper registers are saved.
structure Ports where
  fault : Nat
  exit : Bool → Nat

def pointer (code : Code) (p err i : Nat) :=
  match code.get? i with
  | none => err
  | some _ => p+2*i

def liftOp (a : Nat → Nat) (_out : Ports) : Op → Ins
  | .push d b j => .put (if d then 2 else 1) b (a j)
  | .pop d e z o => .take (if d then 2 else 1) (a e) (a z) (a o)
  | .toss _ _ => .halt false
  | .stop _ => .halt false

def dispatch (a : Nat → Nat) (out : Ports) (q : Nat) : Op → Ins
  | .toss z o => .take 0 out.fault (a z) (a o)
  | .stop v => .take 0 out.fault (out.exit v) (out.exit v)
  | _ => .take 0 out.fault (q+1) (q+1)

def emitSim (a : Nat → Nat) (out : Ports) : Nat → Code → Listing
  | _,[] => []
  | p,op::os => dispatch a out p op :: liftOp a out op :: emitSim a out (p+2) os

def interpreter (code : Code) (p : Nat) (out : Ports) :=
  emitSim (pointer code p out.fault) out p code

theorem interpSize (a : Nat → Nat) (out : Ports) (p : Nat) (ops : Code) :
    (emitSim a out p ops).length = 2*ops.length := by
  induction ops generalizing p with
  | nil => rfl
  | cons op os ih =>
    rw [List.length_cons,Nat.mul_succ]
    exact congrArg (fun x => x+2) (ih _)

theorem locateOp {P : Listing} {p i : Nat} {a : Nat → Nat} {out : Ports} {ops : Code}
    {op : Op} (h : Placed P p (emitSim a out p ops)) (u : Fetch ops i op) :
    At P (p+2*i) (dispatch a out (p+2*i) op) ∧ At P (p+2*i+1) (liftOp a out op) := by
  induction ops generalizing p i with
  | nil => cases i <;> cases u
  | cons v vs ih =>
    cases i with
    | zero =>
      have z : some v = some op := u
      cases z
      exact ⟨h 0 _ rfl,h 1 _ rfl⟩
    | succ i =>
      have l : Placed P p ([dispatch a out p v,liftOp a out v] ++ emitSim a out (p+2) vs) := h
      rw [Nat.mul_succ,Nat.add_comm (2*i),← Nat.add_assoc]
      exact ih (p:=p+2) (i:=i) (placedParts l).right u
#print axioms interpSize
#print axioms locateOp
end SatReview.Gen.Hist.VM

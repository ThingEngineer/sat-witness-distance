import CallingConvention
namespace SatReview.Gen.Hist.VM
open Names
def invocationPorts : Ports := ⟨13,fun b => if b then 14 else 13⟩
def invoke (ops : Code) :=
  let entry := pointer ops 15 13 0
  changeOrder ++ ([Ins.take 3 entry 13 13,Ins.halt false,Ins.halt true] ++
    interpreter ops 15 invocationPorts)

theorem finalReturn {ops : Code} {r : Bank} {s : Config} {v : Bool × Bits}
    (a : Returns invocationPorts r v s) : At (invoke ops) s.pc (.halt v.fst) := by
  cases a with
  | fault => rfl
  | exit b => cases b <;> rfl

def invokeTime (s n : Nat) := movingTime s n + 1 + (2*n+1+1)
def guest (ops : Code) (x b : Bits) := (execute ops b.length ⟨0,x,[]⟩ b).fst

theorem invokeRun (ops : Code) (x b : Bits) (r : Bank) :
    Solves (invoke ops) (drawn 0 x b ([]::r)) (invokeTime x.length b.length) 0
      (fun _ => guest ops x b) := by
  let entry := pointer ops 15 13 0
  have h := placed (invoke ops)
  unfold invoke at h
  dsimp only at h
  have z := placedParts h
  have v := placedParts z.right
  have l : Includes (invoke ops) 0 changeOrder := z.left
  have a := shiftRoute l (reorder x b r)
  have t := pull3 (show At (invoke ops) 12 (.take 3 entry 13 13) from rfl) b x [] [] r
  have p : Placed (invoke ops) 15 (interpreter ops 15 invocationPorts) := v.right
  cases interpreterRun p ⟨0,x,[]⟩ b ([]::r) with
  | intro s u =>
    exact Solves.lead (a.join t) (Solves.lead u.left (Solves.halt (finalReturn u.right) (fun _ _ => rfl)))

theorem zeroTape (ops : Code) (n : Nat) (s : State) :
    execute ops n s (tally n) = execute ops n s [] := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [execute,execute]
    cases ops.get? s.pc with
    | none => rfl
    | some op =>
      cases op with
      | stop => rfl
      | push d v j => exact ih (nextState s false (.push d v j))
      | pop d e z o => exact ih (nextState s false (.pop d e z o))
      | toss z o => exact ih (nextState s false (.toss z o))
#print axioms finalReturn
#print axioms invokeRun
#print axioms zeroTape
end SatReview.Gen.Hist.VM

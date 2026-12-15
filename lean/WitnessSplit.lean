import WitnessHeader
namespace SatReview.Gen.Hist.VM
open Names
variable {P : Listing} {entry : Nat}

theorem reverseWalk (h : Placed P 0 (unpackCode entry)) (x w y : Bits) (r : Bank) :
    Route P ⟨6,w::y::x::r⟩ (2*x.length+1) ⟨entry,w::rev x y::[]::r⟩ := by
  induction x generalizing y with
  | nil => exact take2 (h 6 (.take 2 entry 7 8) rfl) w y [] r
  | cons v x ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm (2*x.length),Nat.add_assoc]
    have a := take2 (h 6 (.take 2 entry 7 8) rfl) w y (v::x) r
    cases v with
    | false => exact (a.join (put1 (h 7 (.put 1 false 6) rfl) w y (x::r))).join (ih _)
    | true => exact (a.join (put1 (h 8 (.put 1 true 6) rfl) w y (x::r))).join (ih _)

def unpackCost (n : Nat) := 2*n+1+(3*n+1)+(2*n+1)

def paired (x w : Bits) := unary x.length (x++w)

theorem headerPath (h : Placed P 0 (unpackCode entry)) (x w : Bits) :
    Route P (initial 2 (paired x w)) (unpackCost x.length) ⟨entry,[w,x,[]]⟩ := by
  have a := headerWalk h x.length 0 (x++w) [[]]
  have b := splitWalk h x w [] []
  have z := reverseWalk h (rev x []) w [] []
  rw [revLen,List.length_nil,Nat.add_zero,undo] at z
  exact (a.join b).join z

def exits : Ports := ⟨9,fun v => if v then 10 else 9⟩
def checker (ops : Code) :=
  unpackCode (pointer ops 11 9 0) ++ ([Ins.halt false,Ins.halt true] ++ interpreter ops 11 exits)

theorem finalBit {z : Bool × Bits} {u : Config} (ops : Code) (h : Returns exits [] z u) :
    At (checker ops) u.pc (.halt z.fst) := by
  cases h with
  | fault => rfl
  | exit v => cases v <;> rfl

theorem checkedRun (ops : Code) (x w : Bits) :
    Solves (checker ops) (initial 2 (paired x w)) (unpackCost x.length+(2*w.length+1+1)) 0
      (fun _ => (execute ops w.length ⟨0,x,[]⟩ w).fst) := by
  have l := placed (checker ops)
  unfold checker at l
  have a := placedParts l
  have i : Placed (checker ops) 11 (interpreter ops 11 exits) := (placedParts a.right).right
  cases interpreterRun i ⟨0,x,[]⟩ w [] with
  | intro u z =>
    exact Solves.lead (headerPath a.left x w) (Solves.lead z.left
      (Solves.halt (finalBit ops z.right) (fun _ _ => rfl)))
#print axioms reverseWalk
#print axioms headerPath
#print axioms finalBit
#print axioms checkedRun
end SatReview.Gen.Hist.VM

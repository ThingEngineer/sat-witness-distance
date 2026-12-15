import DirectPipeline
namespace SatReview.Gen.Hist.VM.Direct
open Names Iso Aff Selector
-- Give both external return addresses distinct physical stop instructions.
def close (P : Listing) := P.map (relocate 0) ++ [Ins.halt false,Ins.halt true]

def found : Reply → Bool
  | .miss _ => false
  | .hit _ => true

theorem stopAt (P : Listing) (k j : Nat) (x : Bits) (v : Reply) :
    At (close P) (trialReturn P k j x v).pc (.halt (found v)) := by
  have h := (placedParts (a:=P.map (relocate 0)) (b:=[Ins.halt false,Ins.halt true])
    (placed (close P))).right
  rw [mapLen,Nat.zero_add] at h
  cases v with
  | miss => exact h 0 _ rfl
  | hit => exact h 1 _ rfl

theorem observe {P : Listing} {s : Config} {n D j k : Nat} {x : Bits} {v : Reply}
    (r : Route P s n (trialReturn P k j x v)) (a : fits D s n)
    (d : Nat) (z : Bits) :
    execute (compile d (close P)) (rate D*n+1) (physical d (close P) s) z =
      (found v,pack (trialReturn P k j x v).data) := by
  have h : Includes (close P) 0 P :=
    (placedParts (a:=P.map (relocate 0)) (b:=[Ins.halt false,Ins.halt true])
      (placed (close P))).left
  have u := shiftRoute h r
  have e (w : Config) : moved 0 w = w := by unfold moved; rw [Nat.zero_add]
  rw [e,e] at u
  cases routePath d u a with
  | intro t b =>
    cases Nat.le.dest b.left with
    | intro m eq =>
      rw [← eq,Nat.add_assoc,runPath b.right]
      exact haltExec (s:=physical d (close P) (trialReturn P k j x v))
        (linked d (stopAt P k j x v) 0 (.stop (found v)) rfl) (m+1) (Nat.succ_pos _) _
#print axioms stopAt
#print axioms observe
end SatReview.Gen.Hist.VM.Direct

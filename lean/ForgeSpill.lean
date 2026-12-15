import ForgeSave
namespace SatReview.Gen.Hist.VM.Forge
open Names Iso Aff Selector Schedule Query
def spillCode (i j : Nat) := connect (saveListing (i+2) (j+2)) (Query.transfer 1 (i+2))
def spillFee (d : Nat) := 1+(4*d+1)+(2*d+1)
def spill (i j : Nat) : Block :=
  ⟨spillCode (i+2) (j+2),_,together (together (Budget.fixed 1) (lin 4 1)) (lin 2 1)⟩

variable {i j d : Nat} {F : Bits → Bits → Bank}
theorem spillRun (h : PairAt i j F) (a b : Bits) (l : a.length ≤ d) :
    Runs (spillCode i j) ([]::[]::F a b) (spillFee d) ([]::[]::F a (packetWord a b)) := by
  let P := saveListing (i+2) (j+2)
  have u := putPort (show At P 0 (.put (j+2) false 1) from rfl)
    (shifted (h.right a) [[],[]]) b
  have v : Runs P ([]::[]::F a b) (1+(4*a.length+1)) ([]::rev a []::F [] (packetWord a b)) :=
    u.join (writeLoop h a b [] [])
  have t := transferRun (i:=1) (j:=i+2) (fun x y => []::x::F y (packetWord a b))
    (fun y => ⟨[[]],F y (packetWord a b),rfl,fun _ => rfl⟩)
    (fun x => shifted (h.left _) [[],x]) (rev a []) []
  rw [revLen,List.length_nil,Nat.add_zero,undo] at t
  exact (v.thenRun t).grow (Nat.add_le_add
    (Nat.add_le_add_left (Nat.succ_le_succ (Nat.mul_le_mul_left 4 l)) _)
    (Nat.succ_le_succ (Nat.mul_le_mul_left 2 l)))

theorem saveAt (h : PairAt i j F) (a b : Bits) (l : a.length ≤ d) :
    Good d (spill i j) (F a b) (F a (packetWord a b)) :=
  ⟨spillRun (liftPair h [[],[]]) a b l⟩
#print axioms spillRun
#print axioms saveAt
end SatReview.Gen.Hist.VM.Forge

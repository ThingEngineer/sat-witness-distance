import AffineLoop
namespace SatReview.Gen.Hist.VM.Aff
open Names Iso
-- Select the block for the next hash bit. Missing bits use the false branch.
def branch (B : Bool → Listing) : Listing :=
  let p := 1+(B false).length+1
  let q := p+(B true).length
  [Ins.take 1 1 1 p] ++ ((B false).map (relocate 1) ++
    ([Ins.take 7 q q q] ++ (B true).map (relocate p)))

def secondPC (B : Bool → Listing) := 1+(B false).length+1
def endPC (B : Bool → Listing) := secondPC B + (B true).length

theorem branchLen (B : Bool → Listing) : (branch B).length = endPC B := by
  unfold branch endPC secondPC
  dsimp only
  rw [lenCat,lenCat,lenCat,mapLen,mapLen]
  have h (x y : Nat) : 1+(x+(1+y)) = 1+x+1+y := by rw [← Nat.add_assoc 1,← Nat.add_assoc]
  exact h _ _

variable {B : Bool → Listing} {n : Nat} {x : Bits} {y r : Bank}
theorem branchParts (B : Bool → Listing) :
    Includes (branch B) 1 (B false) ∧
    At (branch B) (1+(B false).length) (.take 7 (endPC B) (endPC B) (endPC B)) ∧
    Includes (branch B) (secondPC B) (B true) := by
  have l := placed (branch B)
  unfold branch at l
  dsimp only at l
  have a := placedParts (placedParts l).right
  have b := placedParts a.right
  rw [mapLen] at b
  exact ⟨a.left,b.left 0 _ rfl,b.right⟩

theorem branchRun (a : Bits) (h : Runs (B (a.getD 0 false)) (x::a.drop 1::r) n y)
    (e : Empty7 y) : Runs (branch B) (x::a::r) (1+n+1) y := by
  have l := branchParts B
  have t := take1 (show At (branch B) 0 (.take 1 1 1 (secondPC B)) from rfl) x a r
  unfold Runs
  rw [branchLen]
  cases a with
  | nil => exact (t.join (h.atPC l.left)).join (jump7 l.right.left e)
  | cons b a =>
    cases b with
    | false => exact (t.join (h.atPC l.left)).join (jump7 l.right.left e)
    | true => exact (t.join (h.atPC l.right.right)).weaken (Nat.le_succ _)
#print axioms branchLen
#print axioms branchParts
#print axioms branchRun
end SatReview.Gen.Hist.VM.Aff

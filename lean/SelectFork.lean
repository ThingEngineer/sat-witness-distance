import SelectMachine
namespace SatReview.Gen.Hist.VM.Selector
open Names Iso Aff
-- The selector leaves [] on a direct decision or [true] on a vote.
-- Both continuations receive the original packet bank and emit the
-- existing two-address miss/hit convention.
def votePC (D : Listing) := 1+D.length+2
def forkEnd (D V : Listing) := votePC D+V.length

def splitCode (D V : Listing) : Listing :=
  let z := forkEnd D V
  [Ins.take 4 1 1 (votePC D)] ++ (D.map (relocate 1) ++
    ([Ins.take 1 z z z, Ins.take 2 (z+1) (z+1) (z+1)] ++ V.map (relocate (votePC D))))

theorem splitLen (D V : Listing) : (splitCode D V).length = forkEnd D V := by
  unfold splitCode forkEnd votePC
  dsimp only
  rw [lenCat,lenCat,lenCat,mapLen,mapLen]
  have e (x y : Nat) : 1+(x+(2+y)) = 1+x+2+y := by rw [← Nat.add_assoc 1,← Nat.add_assoc]
  exact e _ _

theorem splitParts (D V : Listing) :
    let z := forkEnd D V
    Includes (splitCode D V) 1 D ∧
    At (splitCode D V) (1+D.length) (.take 1 z z z) ∧
    At (splitCode D V) (1+D.length+1) (.take 2 (z+1) (z+1) (z+1)) ∧
    Includes (splitCode D V) (votePC D) V := by
  have t := placed (splitCode D V)
  unfold splitCode at t
  dsimp only at t
  have i := placedParts (placedParts t).right
  have a := placedParts i.right
  rw [mapLen] at a
  exact ⟨i.left,a.left 0 _ rfl,a.left 1 _ rfl,a.right⟩

theorem directReturn (D V : Listing) (k j : Nat) (x : Bits) (v : Reply) :
    Route (splitCode D V) (moved 1 (trialReturn D k j x v)) 1
      (trialReturn (splitCode D V) k j x v) := by
  have a := (splitParts D V).right
  cases v with
  | miss b =>
    unfold trialReturn
    dsimp only
    rw [splitLen]
    exact take1 a.left x [] (b::tally j::[]::zeros k)
  | hit w =>
    unfold trialReturn
    dsimp only
    rw [splitLen]
    exact take2 a.right.left w x [] ([]::[]::zeros k)

theorem voteReturn (D V : Listing) (k j : Nat) (x : Bits) (v : Reply) :
    moved (votePC D) (trialReturn V k j x v) = trialReturn (splitCode D V) k j x v := by
  cases v <;> unfold trialReturn <;> dsimp only <;> rw [splitLen] <;> rfl
#print axioms splitLen
#print axioms splitParts
#print axioms directReturn
#print axioms voteReturn
end SatReview.Gen.Hist.VM.Selector

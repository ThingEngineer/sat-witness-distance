import AffineAnswer
namespace SatReview.Gen.Hist.VM.Aff
open Names Iso
-- The two continuations are C.length for a miss and C.length+1 for a hit.
-- Miss jumps over the clipper. Hit clips and jumps over the miss exit.
def finish (C : Listing) : Listing :=
  let p := C.length+1+clipCode.length
  let z := p+1
  C.map (relocate 0) ++ ([Ins.take 1 z z z] ++
    (clipCode.map (relocate (C.length+1)) ++ [Ins.take 2 (z+1) (z+1) (z+1)]))

theorem finishLen (C : Listing) : (finish C).length = C.length+1+clipCode.length+1 := by
  unfold finish
  dsimp only
  rw [lenCat,lenCat,lenCat,mapLen,mapLen]
  rfl

theorem finishParts (C : Listing) :
    let z := (finish C).length
    Includes (finish C) 0 C ∧
    At (finish C) C.length (.take 1 z z z) ∧
    Includes (finish C) (C.length+1) clipCode ∧
    At (finish C) (C.length+1+clipCode.length) (.take 2 (z+1) (z+1) (z+1)) := by
  dsimp only
  rw [finishLen]
  have l := placed (finish C)
  unfold finish at l
  dsimp only at l
  have u := placedParts l
  have v := placedParts u.right
  have w := placedParts v.right
  rw [mapLen,Nat.zero_add] at v
  rw [mapLen,mapLen,Nat.zero_add] at w
  exact ⟨u.left,v.left 0 _ rfl,w.left,w.right 0 _ rfl⟩

def widthOf : Reply → Nat
  | .hit w => w.length
  | .miss _ => 0

theorem finishRun (C : Listing) (k j : Nat) (x : Bits) (v : Reply) :
    Route (finish C) (trialReturn C k j x v) (clipTime x.length (widthOf v)+1)
      (trialReturn (finish C) k j x (projection (leading x) v)) := by
  have h := (finishParts C).right
  cases v with
  | miss b =>
    exact (take1 h.left x [] (b::tally j::[]::zeros k)).weaken (Nat.le_add_left _ _)
  | hit w =>
    have t := shiftRoute h.right.left (clipRun w x k)
    exact t.join (take2 h.right.right (w.take (leading x)) x [] ([]::[]::zeros k))
#print axioms finishLen
#print axioms finishParts
#print axioms finishRun
end SatReview.Gen.Hist.VM.Aff

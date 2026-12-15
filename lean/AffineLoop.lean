import AffineBlocks
namespace SatReview.Gen.Hist.VM.Aff
open Names Iso
-- The back edge polls the reserved empty register 7.
def loopBlock (i : Nat) (P : Listing) : Listing :=
  [Ins.take i (1+P.length+1) 1 1] ++
    (P.map (relocate 1) ++ [Ins.take 7 0 0 0])

variable {P : Listing} {i n m : Nat} {x y z : Bank}

theorem loopLen (i : Nat) (P : Listing) : (loopBlock i P).length = 1+P.length+1 := by
  rw [loopBlock,lenCat,lenCat,mapLen]
  exact (Nat.add_assoc 1 P.length 1).symm

theorem loopPlaced (i : Nat) (P : Listing) :
    Includes (loopBlock i P) 1 P ∧ At (loopBlock i P) (1+P.length) (.take 7 0 0 0) := by
  have l := placed (loopBlock i P)
  unfold loopBlock at l
  have u := placedParts (placedParts l).right
  have v := u.right
  rw [mapLen] at v
  exact ⟨u.left,v 0 _ rfl⟩

def Empty7 (x : Bank) := ∃ a b c d e f g r, x = a::b::c::d::e::f::g::[]::r
theorem jump7 {p q : Nat} (a : At P p (.take 7 q q q)) (v : Empty7 x) :
    Route P ⟨p,x⟩ 1 ⟨q,x⟩ := by
  cases v with
  | intro a0 u =>
    cases u with
    | intro b u =>
      cases u with
      | intro c u =>
        cases u with
        | intro d u =>
          cases u with
          | intro e u =>
            cases u with
            | intro f u =>
              cases u with
              | intro g u =>
                cases u with
                | intro r h => rw [h]; exact pull7 a a0 b c d e f g [] r

theorem loopZero (P : Listing) (xs r : Bank) :
    Runs (loopBlock xs.length P) (xs++([]::r)) 1 (xs++([]::r)) := by
  unfold Runs
  rw [loopLen]
  exact Route.one (Step.take xs [] r (show At (loopBlock xs.length P) 0
    (.take xs.length (1+P.length+1) 1 1) from rfl))

theorem loopNext (xs : Bank) (b : Bits) (r : Bank) (h : Runs P (xs++(b::r)) n y)
    (e : Empty7 y) (v : Runs (loopBlock xs.length P) y m z) :
    Runs (loopBlock xs.length P) (xs++((false::b)::r)) (1+n+1+m) z := by
  have a := Step.take xs (false::b) r (show At (loopBlock xs.length P) 0
    (.take xs.length (1+P.length+1) 1 1) from rfl)
  have l := loopPlaced xs.length P
  exact (((Route.one a).join (h.atPC l.left)).join (jump7 l.right e)).join v
#print axioms loopLen
#print axioms loopPlaced
#print axioms jump7
#print axioms loopZero
#print axioms loopNext
end SatReview.Gen.Hist.VM.Aff

import RoundHeader
namespace SatReview.Gen.Hist.VM
open Names
def resting (p k : Nat) (x b : Bits) := roundState p x b 0 ([]::zeros k)
def ready (p k : Nat) (x w : Bits) : Config := ⟨p,w::x::[]::[]::[]::zeros k⟩
def resultState (miss hit k : Nat) (x : Bits) : Reply → Config
  | .miss b => resting miss k x b
  | .hit w => ready hit k x w

def trialReturn (T : Listing) (k j : Nat) (x : Bits) : Reply → Config
  | .miss b => roundState T.length x b j ([]::zeros k)
  | .hit w => ready (T.length+1) k x w

-- The level supplied in register 3 is j, requesting level j+1.
-- A miss preserves j and leaves unspent tape in register 2.
def TrialRuns (c : Clock) (T : Listing) (k : Nat) (d : Clock) (F : TrialFn) :=
  (∀ x j, shrinkingTape (F x j)) ∧
  ∀ x j b, j ≤ leading x → b.length ≤ c.bound x.length →
    Route T (roundState 0 x b j ([]::zeros k)) (d.bound x.length) (trialReturn T k j x (F x j b))

def loopCode (T : Listing) (p ok : Nat) : Listing :=
  .take 3 (p+1+T.length+2) (p+1) (p+1) ::
    (T.map (relocate (p+1)) ++ [Ins.take 1 p p p, Ins.take 2 ok ok ok])

theorem loopSize (T : Listing) (p ok : Nat) : (loopCode T p ok).length = T.length+3 := by
  rw [loopCode,List.length_cons,lenCat,mapLen]
  rfl

structure LoopAt (P T : Listing) (p ok : Nat) : Prop where
  test : At P p (.take 3 (p+1+T.length+2) (p+1) (p+1))
  body : Includes P (p+1) T
  back : At P (p+1+T.length) (.take 1 p p p)
  done : At P (p+1+T.length+1) (.take 2 ok ok ok)

theorem loopAt {P T : Listing} {p ok : Nat} (l : Placed P p (loopCode T p ok)) :
    LoopAt P T p ok := by
  have u := placedParts (a:=[Ins.take 3 (p+1+T.length+2) (p+1) (p+1)])
    (b:=T.map (relocate (p+1)) ++ [Ins.take 1 p p p, Ins.take 2 ok ok ok]) l
  have z := placedParts u.right
  have a := z.right
  rw [mapLen] at a
  exact ⟨u.left 0 _ rfl,z.left,a 0 _ rfl,a 1 _ rfl⟩
#print axioms loopSize
#print axioms loopAt
end SatReview.Gen.Hist.VM

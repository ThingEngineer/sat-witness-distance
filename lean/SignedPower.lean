import SignedSum
namespace SatReview.Gen.Hist.Walsh
open Names
def sq (x : Z) := x*x
def cube (x : Z) := sq x*x
def quart (x : Z) := sq (sq x)
def energyZ (x : Z) := square (mag x)
def fourthZ (x : Z) := square (energyZ x)

theorem sqNat (n : Nat) : sq (num n) = num (square n) := numMul _ _
theorem sqNeg (x : Z) : sq (-x) = sq x := by unfold sq; rw [nm,mn,nn]
theorem sqVal (x : Z) : sq x = num (energyZ x) := by
  cases x with
  | mk a b h =>
    cases h with
    | inr t =>
      cases t
      exact sqNat a
    | inl t =>
      cases t
      have r : (⟨0,b,Or.inl rfl⟩ : Z) = -num b := (diffZero b).symm
      rw [r,sqNeg,sqNat]
      have e : mag (-num b) = b := (congrArg mag (diffZero b)).trans (Nat.zero_add b)
      rw [energyZ,e]

theorem quartVal (x : Z) : quart x = num (fourthZ x) := by
  rw [quart,sqVal x,sqNat]; rfl
theorem sqMul (x y : Z) : sq (x*y) = sq x*sq y := flipMul _ _ _ _
theorem sqZero : sq (num 0) = num 0 := rfl
theorem two (x : Z) : num 2*x = x+x := by rw [← numAdd 1 1,distR,om]
theorem sqPlus (x y : Z) :
    sq (x+y) = (sq x+sq y)+num 2*(x*y) := by
  unfold sq
  rw [distR,dist,dist y,ac (y*x),mc y x,flipAdd,two]

theorem cubeNeg (x : Z) : cube (-x) = -cube x := by rw [cube,sqNeg,mn]; rfl
theorem cubeMul (x y : Z) : cube (x*y) = cube x*cube y := by
  unfold cube
  rw [sqMul,flipMul]
theorem quartNeg (x : Z) : quart (-x) = quart x := by rw [quart,sqNeg]; rfl

theorem cubicPair (x y : Z) :
    (sq x + sq y)*(x*y) = cube x*y + x*cube y := by
  rw [distR,← ma,rot (sq y) x]; rfl

theorem quartPlus (x y : Z) :
    quart (x+y) = ((quart x+quart y)+num 6*(sq x*sq y)) +
      num 4*(cube x*y + x*cube y) := by
  rw [quart,sqPlus,sqPlus,sqPlus,sqMul,sqNat,sqMul x y,aa (sq (sq x)+sq (sq y)),
    ← distR, numAdd,rot (sq x+sq y) (num 2),cubicPair,← ma (num 2) (num 2),numMul]
  rfl
#print axioms sqNat
#print axioms sqNeg
#print axioms sqVal
#print axioms quartVal
#print axioms sqMul
#print axioms sqZero
#print axioms two
#print axioms sqPlus
#print axioms cubeNeg
#print axioms cubeMul
#print axioms quartNeg
#print axioms cubicPair
#print axioms quartPlus
end SatReview.Gen.Hist.Walsh
